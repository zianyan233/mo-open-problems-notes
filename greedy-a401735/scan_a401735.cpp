// g++ -O3 -march=native -std=c++20 scan_a401735.cpp -o scan_a401735
// scan_a401735 [inclusive-N [prefix-to-print]] [--audit]
// Compile with -fopenmp to parallelize the optional independent mex audit.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Color = std::uint16_t;

class Masks {
    int stride;
    std::vector<Word> data;
public:
    Masks(int rows, int words) : stride(words), data(std::size_t(rows) * words) {}
    Word* operator[](int row) { return data.data() + std::size_t(row) * stride; }
    void clear() { std::fill(data.begin(), data.end(), 0); }
};

std::size_t start(int x) { return std::size_t(x) * (x + 1) / 2; }
Word bit(int i) { return Word{1} << (i % 64); }

// Bit t of the intersection corresponds to two corners (s-t,j), (s-t,t).
// Padding the reversed rows lets us read two whole words at either end.
void remove_squares(Word* available, const Word* anti, const Word* rev,
                    int first, int last, int displacement) {
    const int base = first * 64 + displacement;
    const Word* a = rev + base / 64;
    const int shift = base % 64;
    if (shift == 0) {
        for (int w = first; w <= last; ++w)
            available[w] &= ~(anti[w] & a[w - first]);
    } else {
        for (int w = first; w <= last; ++w) {
            const int k = w - first;
            const Word aligned = (a[k] >> shift) | (a[k+1] << (64-shift));
            available[w] &= ~(anti[w] & aligned);
        }
    }
}

std::vector<Color> evaluate(int n) {
    const int words = n / 64 + 1;
    const int pivot = 64 * (words + 1);
    Masks left(n+1, words), reversed(n+1, words+4), anti(2*n+1, words);
    std::vector<Color> grid(start(n+1));
    std::vector<Word> available(words);
    std::uint64_t todo = 0;
    for (int x = 0; x <= n; ++x) {
        for (int y = 0; y <= x; ++y) {
            if ((x & y) != 0) {
                left[x][y/64] |= bit(y);
                ++todo;
            }
        }
    }
    for (int color = 1; todo > 0; ++color) {
        if (color > n) throw std::logic_error("mex exceeds number of sides");
        reversed.clear();
        anti.clear();
        for (int x = 1; x <= n; ++x) {
            Word* remaining = left[x];
            const int last = x/64;
            std::copy_n(remaining, last+1, available.data());
            for (int w = 0; w <= last; ++w) {
                while (available[w]) {
                    const int j = 64*w + std::countr_zero(available[w]);
                    const Word chosen = bit(j);
                    available[w] ^= chosen;
                    remaining[w] ^= chosen;
                    --todo;
                    grid[start(x) + j] = color;
                    // Install both orientations before testing later positions,
                    // including the diagonal target t=x.
                    reversed[x][(pivot-j)/64] |= bit(pivot-j);
                    reversed[j][(pivot-x)/64] |= bit(pivot-x);
                    Word* sum = anti[x+j];
                    sum[w] |= chosen;
                    sum[last] |= bit(x);
                    remove_squares(available.data(), sum, reversed[j], w, last, pivot-x-j);
                }
            }
        }
    }
    return grid;
}

// Certify the completed array in a different orientation. For a fixed gap h,
// let (h+j,j) be the southwest corner and (h+t,t), t>j, the target.
// The two remaining corners are read in ordinary (unreversed) row masks.
void audit(int n, const std::vector<Color>& grid) {
    const int words = n/64 + 1;
    Masks row(n+1, words+2), slope(n+1, words), alive(n+1, words);
    for (int h = 0; h <= n; ++h) {
        int last = n-h;
        std::fill_n(alive[h], last/64, ~Word{0});
        alive[h][last/64] = ~Word{0} >> (63-last%64);
    }
    int max_color = *std::max_element(grid.begin(), grid.end());
    for (int c = 0; c <= max_color; ++c) {
        row.clear();
        slope.clear();
        for (int x = 0; x <= n; ++x) {
            const Color* values = grid.data() + start(x);
            for (int j = 0; j <= x; ++j) {
                if (values[j] == c) {
                    row[x][j/64] |= bit(j);
                    row[j][x/64] |= bit(x);
                    slope[x-j][j/64] |= bit(j);
                }
            }
        }
        int bad_gap = n+1;
        #ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic,16) reduction(min:bad_gap)
        #endif
        for (int h = 0; h <= n; ++h) {
            int length = (n-h)/64 + 1;
            std::vector<Word> blocked(length);
            int sh = h % 64;
            for (int w = 0; w < length; ++w) {
                Word choices = slope[h][w];
                while (choices) {
                    int b = std::countr_zero(choices);
                    int j = 64*w+b;
                    choices &= choices-1;
                    const Word* north = row[h+j];
                    const Word* east = row[j] + h/64;
                    // Handle the source word separately to enforce t>j.
                    Word aligned = east[w] >> sh;
                    if (sh) aligned |= east[w+1] << (64-sh);
                    blocked[w] |= north[w] & aligned & ((~Word{1}) << b);
                    if (sh) {
                        for (int u = w+1; u < length; ++u) {
                            Word pair = (east[u] >> sh) | (east[u+1] << (64-sh));
                            blocked[u] |= north[u] & pair;
                        }
                    } else {
                        for (int u = w+1; u < length; ++u)
                            blocked[u] |= north[u] & east[u];
                    }
                }
            }
            for (int w = 0; w < length; ++w) {
                Word pending = alive[h][w]; // values at least c
                Word higher = pending & ~slope[h][w];
                if ((blocked[w] & pending) != higher)
                    bad_gap = std::min(bad_gap, h);
                alive[h][w] = higher;
            }
        }
        if (bad_gap <= n)
            throw std::logic_error("mex audit failed for color " + std::to_string(c)
                                   + " gap " + std::to_string(bad_gap));
    }
    std::cout << "mex_audit triangular_cells " << grid.size()
              << " colors_zero_through " << max_color << " passed\n";
}

struct First {
    int diag = -1, off_x = -1, off_y = -1;
    std::uint64_t off_count = 0, diag_count = 0;
};

int integer(const char* arg) {
    std::size_t end = 0;
    int n = std::stoi(arg, &end);
    if (arg[end] != '\0' || n < 0 || n > 65534)
        throw std::invalid_argument("expected an integer between 0 and 65534");
    return n;
}

int main(int argc, char** argv) try {
    bool check = argc > 1 && std::string(argv[argc-1]) == "--audit";
    if (check) --argc;
    if (argc > 3) throw std::invalid_argument("usage: scan_a401735 [N [prefix]] [--audit]");
    int n = argc > 1 ? integer(argv[1]) : 3000;
    int prefix = argc > 2 ? integer(argv[2]) : -1;
    if (prefix > n) throw std::invalid_argument("prefix exceeds N");
    const auto grid = evaluate(n);
    std::vector<First> first(*std::max_element(grid.begin(), grid.end()) + 1);
    std::uint64_t checked = 0, equal = 0, violations = 0;
    int prior = 0;
    std::cout << "inclusive_N " << n << "\n";
    for (int x = 0; x <= n; ++x) {
        const auto* row = grid.data() + start(x);
        for (int y = 0; y < x; ++y) {
            int c = row[y];
            auto& f = first[c];
            ++f.off_count;
            if (f.off_x < 0) { f.off_x = x; f.off_y = y; }
            ++checked;
            equal += (c == prior);
            if (c > prior) {
                if (violations == 0)
                    std::cout << "first_violation x y color previous_diagonal_max "
                              << x << ' ' << y << ' ' << c << ' ' << prior << "\n";
                ++violations;
            }
        }
        int diag = row[x];
        if (first[diag].diag < 0) first[diag].diag = x;
        ++first[diag].diag_count;
        prior = std::max(prior, diag);
        if (x == 2500 || x == 3000 || x == 32769 || x == n)
            std::cout << "checkpoint x checked violations equal diagonal_max " << x << ' '
                      << checked << ' ' << violations << ' ' << equal << ' ' << prior << "\n";
        if (x <= prefix) {
            std::cout << "row " << x;
            for (int y = 0; y <= x; ++y) std::cout << ' ' << row[y];
            std::cout << "\n";
        }
    }
    std::cout << "color first_diagonal first_off_x first_off_y diagonal_count off_count\n";
    for (std::size_t c = 0; c < first.size(); ++c) {
        const auto& f = first[c];
        std::cout << c << ' ' << f.diag << ' ' << f.off_x << ' ' << f.off_y << ' '
                  << f.diag_count << ' ' << f.off_count << "\n";
    }
    std::cout << "diagonal_0_to_" << std::min(n,63);
    for (int x = 0; x <= std::min(n,63); ++x) std::cout << ' ' << grid[start(x)+x];
    std::cout << "\n";
    if (check) audit(n, grid);
    return violations > 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 2;
}
