// Recompute a strip directly by mex and verify a proposed period by state equality.
// Usage: certify_strip [height [start [period]]]; all coordinates start at zero.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint16_t;

int number(const char* text) {
    std::size_t end;
    int v = std::stoi(text, &end);
    if (text[end] || v < 0) throw std::invalid_argument("expected a nonnegative integer");
    return v;
}

int main(int argc, char** argv) try {
    if (argc > 4) throw std::invalid_argument("usage: certify_strip [height [start [period]]]");
    int h = argc >= 2 ? number(argv[1]) : 153;
    int s = argc >= 3 ? number(argv[2]) : 71917094;
    int p = argc >= 4 ? number(argv[3]) : 19660800;
    if (p == 0 || h < 1 || h > 4096 || std::int64_t(s)+p+h > 2147483647)
        throw std::invalid_argument("require 1 <= height <= 4096, period > 0, and int-sized range");
    int ring = std::bit_ceil(unsigned(h+1));
    int pitch = h + 1;
    std::vector<Word> columns(ring*pitch), slopes(ring*pitch), rows(2*ring*pitch);
    std::vector<Word> sample(h*pitch);
    std::vector<int> maxima(pitch, -1), first_x(pitch, -1);
    for (int x = 0; x < s+p+h; ++x) {
        int slot = x & (ring-1);
        Word* column = columns.data() + slot*pitch;
        for (int y = 0; y <= h; ++y) {
            int length = std::min(x,y);
            int low = y-length;
            // A fixed slope holds the southwest predecessors in ascending y.
            int line = (unsigned(x)-unsigned(y)) & (ring-1);
            Word* slope = slopes.data() + line*pitch;
            Word* row = rows.data() + y*(2*ring);
            const Word* horizontal = row + ring + slot - length;
            Word blocked = 0;
            for (int i = 0; i < length; ++i)
                blocked |= horizontal[i] & column[low+i] & slope[low+i];
            int color = std::countr_one(blocked);
            if (color >= 16) throw std::overflow_error("strip needs a wider one-hot mask");
            Word value = Word{1} << color;
            column[y] = slope[y] = row[slot] = row[ring+slot] = value;
            if (color > maxima[y]) { maxima[y] = color; first_x[y] = x; }
        }
        if (x >= s && x < s+h)
            std::copy_n(column, pitch, sample.data() + (x-s)*pitch);
        if (x >= s+p) {
            const Word* expected = sample.data() + (x-s-p)*pitch;
            for (int y = 0; y <= h; ++y)
                if (column[y] != expected[y]) {
                    std::cerr << "period mismatch at x=" << x << " y=" << y << "\n";
                    return 1;
                }
        }
    }
    std::cout << "strip_height " << h << " period_start " << s << " period " << p
              << " equal_window_columns " << h << " computed_columns " << s+p+h << "\n";
    int global = *std::max_element(maxima.begin(), maxima.end());
    std::cout << "strip_max " << global << "\nrow max_over_all_x first_x_attaining_max\n";
    for (int y = 0; y <= h; ++y)
        std::cout << y << ' ' << maxima[y] << ' ' << first_x[y] << "\n";
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 2;
}
