// Exact normal-play solver for MO 401753. Build with -O3 -std=c++20.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Pos = std::vector<int>;
using U64 = std::uint64_t;

std::ostream& operator<<(std::ostream& out, const Pos& p) {
    out << '{';
    for (size_t i = 0; i < p.size(); ++i) out << (i ? "," : "") << p[i];
    return out << '}';
}

struct VectorHash {
    size_t operator()(const Pos& p) const {
        size_t h = p.size();
        for (int x : p) h = (h ^ static_cast<unsigned>(x)) * 1099511628211ULL;
        return h;
    }
};

// Quotients count all single subtractions, including the final deletion.
bool pair_p(int a, int b) {
    int parity = 0;
    while (a) {
        parity ^= (b / a) & 1;
        int r = b % a;
        b = a;
        a = r;
    }
    return parity == 0;
}

// The visitor returns true to stop. Repeated occurrences of the same value
// pair give the same successor, but an equal pair needs two occurrences.
template<class Visitor> bool visit_moves(const Pos& p, Visitor visit) {
    Pos q;
    q.reserve(p.size());
    for (int i = static_cast<int>(p.size()) - 1; i > 0; --i) {
        if (i + 1 < static_cast<int>(p.size()) && p[i] == p[i+1]) continue;
        for (int j = i - 1; j >= 0; --j) {
            if (j + 1 < i && p[j] == p[j+1]) continue;
            q = p;
            int difference = p[i] - p[j];
            if (difference == 0) {
                q.erase(q.begin() + i);
            } else {
                auto dest = std::upper_bound(q.begin(), q.begin() + i, difference);
                std::move_backward(dest, q.begin() + i, q.begin() + i + 1);
                *dest = difference;
            }
            if (visit(q, p[i], p[j])) return true;
        }
    }
    return false;
}

// Two bits per combinadic rank, with pages allocated only on demand.
// Saturating binomials and a vector-key fallback preserve exactness on overflow.
class Game {
    static constexpr int max_x = 1024, max_k = 14, page_shift = 13;
    static constexpr U64 limit = std::numeric_limits<U64>::max();
    using Page = std::array<std::uint8_t, (1 << page_shift) / 4>;
    std::array<std::unordered_map<U64, std::unique_ptr<Page>>, max_k + 1> pages;
    std::array<std::array<U64, max_k + 1>, max_x + max_k> choose{};
    std::unordered_map<Pos, bool, VectorHash> fallback;

    U64 rank(const Pos& p) const {
        if (p.size() > max_k || p.back() > max_x) return limit;
        U64 r = 0;
        for (size_t i = 0; i < p.size(); ++i) {
            U64 term = choose[p[i] + i - 1][i+1];
            if (term >= limit - r) return limit;
            r += term;
        }
        return r;
    }

public:
    Game() {
        for (int n = 0; n < max_x + max_k; ++n) {
            choose[n][0] = 1;
            for (int k = 1; k <= std::min(n, max_k); ++k) {
                U64 a = choose[n-1][k-1], b = choose[n-1][k];
                choose[n][k] = a > limit - b ? limit : a + b;
            }
        }
    }

    bool outcome(const Pos& p) {
        int d = p.front();
        for (int a : p) {
            if (d == 1) return is_p(p);
            d = std::gcd(d,a);
        }
        Pos reduced = p;
        for (int& a : reduced) a /= d;
        return is_p(reduced);
    }

    bool is_p(const Pos& p) {
        if (p.size() == 1) return true;
        if (p.size() == 2) return pair_p(p[0], p[1]);
        if (p.size() == 3 && p.front() == 1) {
            if ((p[1] | p[2]) & 1) return (p[1] & p[2] & 1) != 0;
            return pair_p(p[1]/2,p[2]/2);
        }
        U64 r = rank(p);
        int shift = static_cast<int>((r & 3) * 2);
        std::uint8_t* cell = nullptr;
        if (r != limit) {
            auto& ptr = pages[p.size()][r >> page_shift];
            if (!ptr) ptr = std::make_unique<Page>();
            cell = &(*ptr)[(r & ((1 << page_shift) - 1)) >> 2];
            int cached = (*cell >> shift) & 3;
            if (cached) return cached == 1;
        } else {
            auto it = fallback.find(p);
            if (it != fallback.end()) return it->second;
        }
        bool losing = !visit_moves(p, [&](const Pos& q, int, int) { return is_p(q); });
        if (cell) *cell |= static_cast<std::uint8_t>((losing ? 1 : 2) << shift);
        else fallback.emplace(p, losing);
        return losing;
    }
};

template<class Visitor> bool subsets(const Pos& p, Visitor visit) {
    Pos s;
    auto recur = [&](auto&& self, size_t i) -> bool {
        for (; i < p.size(); ++i) {
            s.push_back(p[i]);
            if (visit(s) || self(self, i+1)) return true;
            s.pop_back();
        }
        return false;
    };
    return recur(recur, 0);
}

void family(Game& g, const Pos& p) {
    if (std::adjacent_find(p.begin(), p.end()) != p.end())
        throw std::invalid_argument("family needs distinct entries");
    std::vector<U64> good(p.size()+1), bad(p.size()+1);
    Pos smallest;
    subsets(p, [&](const Pos& s) {
        if (g.outcome(s)) ++good[s.size()];
        else {
            ++bad[s.size()];
            if (smallest.empty() || s.size() < smallest.size() ||
                (s.size() == smallest.size() && s < smallest)) smallest = s;
        }
        return false;
    });
    std::cout << "family " << p << "  k:P/N";
    for (size_t i = 1; i <= p.size(); ++i)
        std::cout << ' ' << i << ':' << good[i] << '/' << bad[i];
    if (!smallest.empty()) std::cout << "  smallest N " << smallest;
    std::cout << '\n';
}

void analyze(Game& g, Pos p) {
    bool losing = g.outcome(p);
    std::cout << "position " << p << ' ' << (losing ? 'P' : 'N') << "\nP children:";
    visit_moves(p, [&](const Pos& q, int a, int b) {
        if (g.outcome(q)) std::cout << ' ' << a << '-' << b << " -> " << q;
        return false;
    });
    std::cout << "\nline: " << p;
    int moves = 0;
    while (p.size() > 1) {
        Pos next;
        visit_moves(p, [&](const Pos& q, int, int) {
            if (losing || g.outcome(q)) { next = q; return true; }
            return false;
        });
        if (next.empty()) throw std::logic_error("missing optimal move");
        p = std::move(next);
        std::cout << " -> " << p;
        losing = !losing;
        ++moves;
    }
    std::cout << "  (" << moves << " plies)\n";
}

void replies(Game& g, const Pos& p) {
    std::cout << "Openings and second-player replies for " << p << '\n';
    visit_moves(p,[&](const Pos& q,int a,int b) {
        std::cout << "  " << a << '-' << b << " gives " << q;
        if (g.outcome(q)) {
            std::cout << " P\n";
        } else {
            visit_moves(q,[&](const Pos& r,int c,int d) {
                if (!g.outcome(r)) return false;
                std::cout << " N, reply " << c << '-' << d << " returns to " << r << " P\n";
                return true;
            });
        }
        return false;
    });
}

// Enumerate pair-compatible sets in increasing order, pruning a prefix if a
// subset containing its newest member is N. Count by largest member and size.
void census(Game& g, int n, int list_size = 0) {
    if (n > 512) throw std::invalid_argument("census supports N <= 512");
    using Mask = std::array<U64,8>;
    std::vector<Mask> edges(n+1);
    for (int a = 1; a <= n; ++a)
        for (int b = a+1; b <= n; ++b)
            if (pair_p(a,b)) edges[a][(b-1)/64] |= U64{1} << ((b-1)%64);
    std::vector<std::vector<U64>> counts(n+1, std::vector<U64>(n+1));
    std::vector<Pos> best_at(n+1);
    Pos prefix;
    auto recur = [&](auto&& self, Mask allowed) -> void {
        for (size_t word = 0; word < allowed.size(); ++word) while (allowed[word]) {
            int v = static_cast<int>(64*word) + std::countr_zero(allowed[word]) + 1;
            allowed[word] &= allowed[word] - 1;
            bool failed = subsets(prefix, [&](const Pos& small) {
                if (small.size() < 2) return false;
                Pos q = small;
                q.push_back(v);
                return !g.outcome(q);
            });
            if (failed) continue;
            prefix.push_back(v);
            ++counts[v][prefix.size()];
            if (static_cast<int>(prefix.size()) == list_size) std::cout << "witness " << prefix << '\n';
            if (prefix.size() > best_at[v].size()) best_at[v] = prefix;
            Mask next{};
            for (size_t w = word; w < next.size(); ++w) next[w] = allowed[w] & edges[v][w];
            self(self, next);
            prefix.pop_back();
        }
    };
    Mask all{};
    for (int i = 0; i < n; ++i) all[i/64] |= U64{1} << (i%64);
    recur(recur, all);
    std::vector<U64> total(n+1);
    Pos best;
    std::cout << "N  H(N)  witness  counts by size 1..H(N)\n";
    for (int m = 1; m <= n; ++m) {
        for (int k = 1; k <= m; ++k) total[k] += counts[m][k];
        if (best_at[m].size() > best.size()) best = best_at[m];
        std::cout << m << "  " << best.size() << "  " << best << "  ";
        for (size_t k = 1; k <= best.size(); ++k)
            std::cout << (k == 1 ? "" : ",") << total[k];
        std::cout << '\n';
    }
}

// Test a bounded range of possible extra entries, including insertions
// below the current maximum. Reject cheap obstructions first.
void scan(Game& g, const Pos& base, int bound) {
    if (std::adjacent_find(base.begin(),base.end()) != base.end())
        throw std::invalid_argument("scan needs distinct entries");
    std::vector<Pos> tests;
    subsets(base,[&](const Pos& q) {
        if (!g.outcome(q)) throw std::invalid_argument("base is not hereditary P");
        tests.push_back(q);
        return false;
    });
    std::sort(tests.begin(),tests.end(),[](const Pos& a,const Pos& b) {
        if (a.size()!=b.size()) return a.size()<b.size();
        return a<b;
    });
    std::cout << "scan " << base << " in [1," << bound << "]:";
    for (int x = 1; x <= bound; ++x) {
        if (std::binary_search(base.begin(),base.end(),x)) continue;
        bool ok = std::all_of(tests.begin(),tests.end(),[&](const Pos& q) {
            Pos full = q;
            full.insert(std::lower_bound(full.begin(),full.end(),x),x);
            return g.outcome(full);
        });
        if (ok) std::cout << ' ' << x;
    }
    std::cout << '\n';
}

// f_A(x) is the outcome after adjoining x; f_A(0) is the base outcome.
// Store a prefix followed by one certified period when two equal input-phase
// windows are found. If the supplied horizon runs out the prefix is still exact.
struct Row {
    std::vector<unsigned char> values;
    int start = 0, period = 0;
    bool get(int x) const {
        if (period && x >= start) x = start + (x-start) % period;
        return values.at(x);
    }
};

class Profiles {
    Game& game;
    int horizon;
    std::unordered_map<Pos, Row, VectorHash> table;

public:
    Profiles(Game& g, int h) : game(g), horizon(h) {}

    const Row& row(const Pos& p) {
        auto cached = table.find(p);
        if (cached != table.end()) return cached->second;
        int largest = p.back();
        std::vector<const Row*> children;
        int forcing_start = largest + 1;
        long long common = 1;
        visit_moves(p, [&](const Pos& q, int, int) {
            const Row& child = row(q);
            children.push_back(&child);
            forcing_start = std::max(forcing_start, child.start);
            if (!child.period) common = 0;
            if (common && (common = std::lcm(common, (long long)child.period)) > horizon) common = 0;
            return false;
        });
        Row r;
        r.values.push_back(game.outcome(p));
        Pos small = p;
        for (int x = 1; x <= std::min(largest, horizon); ++x) {
            auto it = small.insert(std::upper_bound(small.begin(),small.end(),x),x);
            r.values.push_back(game.outcome(small));
            small.erase(it);
        }
        std::unordered_map<std::string, int> windows;
        for (int x = largest + 1; x <= horizon; ++x) {
            if (common && x >= forcing_start && (x-forcing_start) % common == 0) {
                std::string window(r.values.end()-largest, r.values.end());
                auto [it, fresh] = windows.emplace(std::move(window), x);
                if (!fresh) {
                    r.start = it->second - largest;
                    r.period = x - it->second;
                    break;
                }
            }
            bool win = false;
            for (auto child : children) if (child->get(x)) { win = true; break; }
            if (!win) for (int a : p) if (r.values[x-a]) { win = true; break; }
            r.values.push_back(!win);
        }
        if (r.period) {
            // Minimize the proven period and then pull its start back to the
            // earliest compatible entry of the computed prefix.
            for (int d = 1; d <= r.period/2; ++d) {
                if (r.period % d) continue;
                auto first = r.values.begin() + r.start;
                if (std::equal(first+d, first+r.period, first)) { r.period = d; break; }
            }
            while (r.start && r.values[r.start-1] == r.values[r.start-1+r.period]) --r.start;
            r.values.resize(r.start + r.period);
        }
        return table.emplace(p,std::move(r)).first->second;
    }

    void slice(const Pos& base) {
        if (horizon <= base.back() || std::adjacent_find(base.begin(),base.end()) != base.end())
            throw std::invalid_argument("slice needs a set followed by a larger marked entry");
        std::vector<U64> good(base.size()+2), bad(base.size()+2);
        good[1] = 1; // singleton consisting of the marked entry
        subsets(base,[&](const Pos& q) {
            (game.outcome(q) ? good : bad)[q.size()]++;
            (row(q).get(horizon) ? good : bad)[q.size()+1]++;
            return false;
        });
        std::cout << "family " << base << " with extra " << horizon << "  k:P/N";
        for (size_t k = 1; k < good.size(); ++k)
            std::cout << ' ' << k << ':' << good[k] << '/' << bad[k];
        std::cout << "\nwinning openings:";
        visit_moves(base,[&](const Pos& q,int a,int b) {
            if (row(q).get(horizon)) std::cout << ' ' << a << '-' << b;
            return false;
        });
        for (int a : base) if (row(base).get(horizon-a)) std::cout << ' ' << horizon << '-' << a;
        std::cout << '\n';
    }

    void extensions(const Pos& p) {
        if (std::adjacent_find(p.begin(),p.end()) != p.end())
            throw std::invalid_argument("extensions needs distinct entries");
        bool bad = subsets(p, [&](const Pos& q) { return !game.outcome(q); });
        if (bad) throw std::invalid_argument("base is not hereditary P");
        std::vector<const Row*> rows;
        subsets(p, [&](const Pos& q) { rows.push_back(&row(q)); return false; });
        long long common = 1;
        int start = p.back()+1;
        for (auto r : rows) {
            start = std::max(start,r->start);
            if (!r->period || (common && (common = std::lcm(common,(long long)r->period)) > horizon)) common = 0;
        }
        std::cout << "extensions " << p << " horizon " << horizon;
        if (common) std::cout << "  certified start " << start << " common period " << common;
        std::cout << "\n";
        auto passes = [&](int x) {
            return std::all_of(rows.begin(),rows.end(),[&](auto r) { return r->get(x); });
        };
        int count = 0;
        std::cout << "first (up to 30):";
        for (int x = p.back()+1; x <= horizon; ++x)
            if (passes(x) && ++count <= 30) std::cout << ' ' << x;
        std::cout << "  total " << count << '\n';
        if (common && start+common-1 <= horizon) {
            int periodic_count = 0;
            std::cout << "tail residues (up to 30):";
            for (int x = start; x < start+common; ++x)
                if (passes(x) && ++periodic_count <= 30) std::cout << ' ' << x%common;
            std::cout << "  total " << periodic_count << '\n';
        }
    }
};

// Column-wise version for seeds below 64. One word holds 64 consecutive
// x-values with bit i set iff x+i is P. Only the preceding word is needed.
void stream_extensions(Game& g, const Pos& base, int bound, bool show_near) {
    if (base.back() >= 64 || std::adjacent_find(base.begin(),base.end()) != base.end())
        throw std::invalid_argument("stream requires a set with maximum < 64");
    struct Node {
        Pos base;
        std::vector<int> children;
        U64 steps = 1, word = 0;
        std::vector<U64> known;
        size_t restart = 0, index = 0;
    };
    std::vector<Node> nodes;
    std::vector<int> roots;
    std::unordered_map<Pos,int,VectorHash> ids;
    Profiles profiles(g,4096);
    auto add = [&](auto&& self, const Pos& a) -> int {
        auto known = ids.find(a);
        if (known != ids.end()) return known->second;
        Node node;
        node.base = a;
        const Row& row = profiles.row(a);
        auto word_at = [&](int first) {
            U64 bits = 0;
            for (int i = 0; i < 64; ++i) if (row.get(first+i)) bits |= U64{1} << i;
            return bits;
        };
        node.word = word_at(0);
        if (row.period) {
            // Whole 64-column blocks repeat after lcm(period,64) columns.
            node.restart = (row.start+63)/64;
            int blocks = static_cast<int>(node.restart) + row.period / std::gcd(64,row.period);
            for (int j = 0; j < blocks; ++j) node.known.push_back(word_at(64*j));
        } else {
            visit_moves(a,[&](const Pos& b,int,int) {
                node.children.push_back(self(self,b));
                return false;
            });
            for (int d : a) node.steps |= U64{1} << d;
        }
        int id = static_cast<int>(nodes.size());
        nodes.push_back(std::move(node));
        ids.emplace(a,id);
        return id;
    };
    subsets(base,[&](const Pos& a) {
        if (!g.outcome(a)) throw std::invalid_argument("base is not hereditary P");
        roots.push_back(add(add,a));
        return false;
    });
    std::cout << "stream " << base << " horizon " << bound << " rows " << nodes.size() << "\n";
    std::sort(roots.begin(),roots.end(),[&](int a,int b) {
        return nodes[a].base.size() < nodes[b].base.size();
    });
    std::vector<U64> passed(base.size()+1);
    U64 count = 0;
    Pos near;
    constexpr int batch_size = 128;
    std::vector<U64> blocks(nodes.size()*batch_size);
    for (int first = 0; first <= bound/64; first += batch_size) {
        int length = std::min(batch_size,bound/64-first+1);
        // Evaluate a batch in topological order so that OR over children
        // reads contiguous words and can be vectorized.
        for (size_t id = 0; id < nodes.size(); ++id) {
            Node& v = nodes[id];
            U64* out = blocks.data()+id*batch_size;
            if (!v.known.empty()) {
                for (int j = 0; j < length; ++j) {
                    out[j] = v.known[v.index];
                    if (++v.index == v.known.size()) v.index = v.restart;
                }
                continue;
            }
            std::fill_n(out,length,0);
            for (int c : v.children) {
                const U64* child = blocks.data()+size_t(c)*batch_size;
                for (int j = 0; j < length; ++j) out[j] |= child[j];
            }
            if (first == 0) out[0] = v.word;
            for (int j = (first == 0); j < length; ++j) {
                U64 forbidden = out[j];
                for (int d : v.base) forbidden |= v.word >> (64-d);
                U64 available = ~forbidden, selected = 0;
                while (available) {
                    int i = std::countr_zero(available);
                    selected |= U64{1} << i;
                    available &= ~(v.steps << i);
                }
                v.word = out[j] = selected;
            }
        }
        for (int j = 0; j < length; ++j) {
            int block = first+j;
            U64 matches = ~U64{0};
            if (block == 0) matches = base.back() == 63 ? 0 : matches << (base.back()+1);
            if (block == bound/64 && bound%64 != 63) matches &= (U64{1} << (bound%64+1))-1;
            U64 proper = matches;
            for (size_t i = 0; i < roots.size(); ++i) {
                if (i+1 == roots.size()) proper = matches;
                matches &= blocks[size_t(roots[i])*batch_size+j];
                size_t k = nodes[roots[i]].base.size();
                if (i+1 == roots.size() || nodes[roots[i+1]].base.size() != k)
                    passed[k] += std::popcount(matches);
            }
            if (show_near) {
                U64 missing_full = proper & ~matches;
                while (missing_full && near.size() < 20) {
                    near.push_back(block*64 + std::countr_zero(missing_full));
                    missing_full &= missing_full - 1;
                }
            }
            while (matches) {
                int x = block*64 + std::countr_zero(matches);
                matches &= matches-1;
                if (++count <= 30) std::cout << x << ' ' << std::flush;
            }
        }
    }
    std::cout << "total " << count << "\npassing all subsets of the extension up to size:";
    for (size_t i = 1; i < passed.size(); ++i) std::cout << ' ' << i+1 << ':' << passed[i];
    std::cout << '\n';
    if (show_near) std::cout << "first full N with every proper subset P: " << near << '\n';
}

int positive(std::string s) {
    int v = 0;
    auto [end, error] = std::from_chars(s.data(), s.data() + s.size(), v);
    if (error != std::errc{} || end != s.data() + s.size() || v <= 0)
        throw std::invalid_argument("expected a positive integer");
    return v;
}

int main(int argc, char** argv) {
    try {
        if (argc < 3) throw std::invalid_argument(
            "usage: game_search position|replies|family|outcome ENTRIES... | census N | list N SIZE "
            "| row|rowdata|slice|extensions|scan|stream|near HORIZON ENTRIES...");
        std::string cmd = argv[1];
        if (cmd == "list" && argc == 4) { Game g; census(g,positive(argv[2]),positive(argv[3])); return 0; }
        Pos p;
        bool profile = cmd == "row" || cmd == "slice" || cmd == "rowdata" || cmd == "extensions" || cmd == "scan" || cmd == "stream" || cmd == "near";
        if (profile && argc < 4) throw std::invalid_argument("expected horizon and base");
        for (int i = profile ? 3 : 2; i < argc; ++i) p.push_back(positive(argv[i]));
        std::sort(p.begin(), p.end());
        Game g;
        if (profile) {
            int horizon = positive(argv[2]);
            if ((cmd != "stream" && horizon > 10000000) || p.back() > 1000000)
                throw std::invalid_argument("profile range too large");
            if (cmd == "stream" || cmd == "near") { stream_extensions(g,p,horizon,cmd == "near"); return 0; }
            if (cmd == "scan") { scan(g,p,horizon); return 0; }
            Profiles profiles(g,horizon);
            if (cmd == "extensions") profiles.extensions(p);
            else if (cmd == "slice") profiles.slice(p);
            else {
                const Row& r = profiles.row(p);
                std::cout << "row " << p << " horizon " << horizon
                          << " start " << r.start << " period " << r.period << "  ";
                for (size_t i = 0; i < (cmd == "rowdata" ? r.values.size() : std::min<size_t>(r.values.size(),160)); ++i) {
                    if (r.period && static_cast<int>(i) == r.start) std::cout << '|';
                    std::cout << (r.values[i] ? 'P' : '.');
                }
                std::cout << '\n';
            }
        }
        else if (cmd == "position") analyze(g,p);
        else if (cmd == "replies") replies(g,p);
        else if (cmd == "family") family(g,p);
        else if (cmd == "outcome") std::cout << p << ' ' << (g.outcome(p) ? 'P' : 'N') << '\n';
        else if (cmd == "census" && p.size() == 1) census(g,p[0]);
        else throw std::invalid_argument("invalid command or arguments");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
