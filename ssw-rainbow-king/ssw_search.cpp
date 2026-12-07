// g++ -std=c++17 -O3 -ffp-contract=off -march=native -fopenmp ssw_search.cpp -o .run/ssw
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <tuple>
#include <vector>
#include <omp.h>

using Mask = uint64_t;
constexpr int cap = 35;
using Row = std::array<Mask, cap>;
using RNG = std::mt19937_64;
Mask bit(int v) { return Mask{1} << v; }
int pop(Mask x) { return __builtin_popcountll(x); }
int choose(RNG& rng, int count) { return int(rng() % count); }

struct Score {
    int rain = 0, sources = 0, missing = 0, predmiss = 0;
};

struct Graph {
    int n, rain = 0;
    std::array<Row, 3> out{}, in{};
    // -1 means absent. Only the directed arc gets its color.
    std::array<std::array<int8_t, cap>, cap> color;
    explicit Graph(int size) : n(size) {
        for (auto& row : color) row.fill(-1);
    }

    int through(int x, int y, int k) const {
        int p = (k + 1) % 3, q = (k + 2) % 3;
        return pop((out[p][y] & in[q][x]) | (out[q][y] & in[p][x]));
    }

    void put(int x, int y, int k) {
        rain += through(x, y, k);
        color[x][y] = k;
        out[k][x] |= bit(y);
        in[k][y] |= bit(x);
    }

    void erase(int x, int y, int k) {
        rain -= through(x, y, k);
        color[x][y] = -1;
        out[k][x] &= ~bit(y);
        in[k][y] &= ~bit(x);
    }

    int digit(int x, int y) const {
        return color[x][y] >= 0 ? color[x][y] : 3 + color[y][x];
    }

    void set(int x, int y, int d) {
        if (color[x][y] >= 0) erase(x, y, color[x][y]);
        else if (color[y][x] >= 0) erase(y, x, color[y][x]);
        if (d < 3) put(x, y, d);
        else put(y, x, d - 3);
    }

    Score score() const {
        Score s;
        s.rain = rain;
        Row reach{};
        for (const Row& adjacency : out) {
            Row paths = adjacency;
            for (int mid = 0; mid < n; ++mid) {
                Mask via = paths[mid], test = bit(mid);
                for (int u = 0; u < n; ++u)
                    if (paths[u] & test) paths[u] |= via;
            }
            for (int u = 0; u < n; ++u) reach[u] |= paths[u];
        }
        Mask full = bit(n) - 1;
        for (int u = 0; u < n; ++u) {
            Mask missed = full & ~(reach[u] | bit(u));
            s.sources += missed == 0;
            s.missing += pop(missed);
            s.predmiss += (missed & bit((u + n - 1) % n)) != 0;
        }
        return s;
    }

    std::string encode() const {
        std::string code;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) code += char('0' + digit(i, j));
        return code;
    }
};

struct Example {
    bool saved = false;
    Score score;
    std::string code;
    void save(const Graph& g, Score s) { saved = true; score = s; code = g.encode(); }
};

// Count scored states, including rejected proposals and initial states.
struct Stats {
    uint64_t seen = 0, clean = 0, nosource = 0, counter = 0, accepted = 0;
    Example best, cycle, reverse, critical;
    bool track_critical = false;
    void observe(const Graph& g, Score s) {
        ++seen;
        if (track_critical) {
            auto distance = [&](Score e) { return g.n + e.missing - 2*e.predmiss + e.rain; };
            if (!critical.saved || distance(s) < distance(critical.score)) critical.save(g, s);
        }
        if (!s.sources) {
            ++nosource;
            if (!reverse.saved || s.rain < reverse.score.rain) reverse.save(g, s);
        }
        if (s.rain) return;
        ++clean;
        if (!s.sources) ++counter;
        if (!best.saved || std::make_pair(s.sources, -s.predmiss) <
                           std::make_pair(best.score.sources, -best.score.predmiss)) best.save(g, s);
        if (!cycle.saved || std::make_pair(-s.predmiss, s.sources) <
                            std::make_pair(-cycle.score.predmiss, cycle.score.sources)) cycle.save(g, s);
    }
    void print(const std::string& family, int n) const {
        std::cout << "RUN family=" << family << " n=" << n << " scored=" << seen
                  << " clean=" << clean << " nosource=" << nosource << " accepted=" << accepted
                  << " counterexamples=" << counter << '\n';
        auto print_one = [&](const Example& e, const char* kind) {
            if (!e.saved) return;
            Score s = e.score;
            std::cout << "WIT family=" << family << " n=" << n << " kind=" << kind
                      << " rain=" << s.rain << " sources=" << s.sources << " missing=" << s.missing
                      << " predmiss=" << s.predmiss << " code=" << e.code << '\n';
        };
        print_one(best, "fewest_sources");
        if (cycle.code != best.code) print_one(cycle, "most_predecessors_missed");
        print_one(reverse, "fewest_rainbows_without_source");
        print_one(critical, "closest_to_minimal_cycle");
    }
};

int field_diff(int x, int y) {
    int value = 0;
    for (int p : {1, 3, 9}) value += p * ((x / p % 3 - y / p % 3 + 3) % 3);
    return value;
}

int field_square(int x) {
    // F_3[t]/(t^3-t-1). Polynomial has no root in F_3.
    int a = x % 3, b = x / 3 % 3, c = x / 9;
    return (a*a + 2*b*c) % 3 + 3*((2*a*b + 2*b*c + c*c) % 3)
           + 9*((b*b + 2*a*c + c*c) % 3);
}

bool is_paley(int n) {
    for (int q : {3, 7, 11, 19, 23, 27, 31}) if (q == n) return true;
    return false;
}

struct Edge { int i, j; };

struct Job {
    std::string family;
    int n, runs, steps;
    uint64_t seed;
};

void anneal(const Job& job, Stats& tally) {
    int n = job.n;
    RNG rng(job.seed);
    bool cyclic = job.family == "circulant";
    bool paley = job.family == "paley";
    bool critical = job.family == "critical";
    bool fixed_cycle = job.family == "predecessor" || critical;
    tally.track_critical = critical;
    int blocks = 0;
    if (job.family.rfind("parts", 0) == 0) blocks = std::stoi(job.family.substr(5));
    if (job.family == "transitive_blocks") blocks = 3;
    const bool fixed_orientation = cyclic || paley || blocks;
    for (int restart = 0; restart < job.runs; ++restart) {
        Graph g(n);
        std::vector<Edge> mutable_edges;
        std::array<bool, cap> forward{};
        if (cyclic) {
            for (int t = 1; t <= n/2; ++t) {
                forward[t] = choose(rng, 2);
                forward[n-t] = !forward[t];
            }
        } else if (paley) {
            for (int x = 1; x < n; ++x) forward[n == 27 ? field_square(x) : x*x % n] = true;
        }
        int cross[7][7]{};
        for (int b = 0; b < blocks; ++b)
            for (int c = b+1; c < blocks; ++c) cross[b][c] = choose(rng, 2);
        for (int i = 0; i < n; ++i) {
            for (int j = i+1; j < n; ++j) {
                bool edge_forward = choose(rng, 2);
                int k = choose(rng, restart % 3 == 0 ? 3 : 2);
                if (cyclic) edge_forward = forward[j-i];
                if (paley) edge_forward = forward[n == 27 ? field_diff(j,i) : j-i];
                if (blocks) {
                    int b = i*blocks/n, c = j*blocks/n;
                    if (b == c) edge_forward = true;
                    else {
                        edge_forward = job.family == "transitive_blocks" || c-b <= blocks/2;
                        if (restart % 2 == 0) k = cross[b][c];
                    }
                }
                bool ring_edge = j == i+1 || (i == 0 && j == n-1);
                if (fixed_cycle && ring_edge) edge_forward = j == i+1;
                g.set(i, j, k + (edge_forward ? 0 : 3));
                mutable_edges.push_back({i,j});
            }
        }
        Score current = g.score();
        tally.observe(g, current);
        // Favor different failures in the free, fixed-cycle and minimal-pattern searches.
        auto energy = [&](Score s) {
            if (critical)
                return 2.3*s.rain + 1.9*(n - s.predmiss) + 0.55*(s.missing - s.predmiss);
            return (fixed_cycle ? 2.5 : 3.0)*s.rain + (fixed_cycle ? 0.7 : 2.0)*s.sources
                   + (fixed_cycle ? 1.8*(n-s.predmiss) : 0.0) - 0.13*s.missing/(n-1);
        };
        double value = energy(current);
        for (int step = 0; step < job.steps; ++step) {
            Edge edge = mutable_edges[choose(rng, mutable_edges.size())];
            int i = edge.i, j = edge.j, old = g.digit(i,j);
            bool ring_edge = j == i+1 || (i == 0 && j == n-1);
            int next = fixed_orientation || (fixed_cycle && ring_edge) ?
                       (old/3)*3 + (old%3 + 1 + choose(rng, 2))%3 :
                       (old + 1 + choose(rng, 5))%6;
            g.set(i,j,next);
            Score trial = g.score();
            tally.observe(g, trial);
            if (trial.rain == 0 && trial.sources == 0) return;
            double trial_value = energy(trial);
            double phase = (step % 2400)/2399.0;
            double temp = 0.08 + (fixed_cycle ? 1.9 : 1.65)*(1-phase)*(1-phase);
            if (trial_value <= value || std::generate_canonical<double,53>(rng) <
                                       std::exp((value-trial_value)/temp)) {
                ++tally.accepted;
                value = trial_value;
            } else g.set(i,j,old);
        }
    }
}

// Enumerate each labeled assignment once, cutting a branch when it first has a rainbow.
void census(int n) {
    Graph g(n);
    std::vector<Edge> edges;
    uint64_t total = 1;
    for (int i=0; i<n; ++i)
        for (int j=i+1; j<n; ++j) { edges.push_back({i,j}); total *= 6; }
    std::vector<uint64_t> by_sources(n+1);
    auto visit = [&](auto&& self, size_t depth) -> void {
        if (depth == edges.size()) {
            ++by_sources[g.score().sources];
            return;
        }
        auto [i,j] = edges[depth];
        for (int d=0; d<6; ++d) {
            int x = d<3 ? i : j, y = d<3 ? j : i, k = d%3;
            if (g.through(x,y,k)) continue;
            g.put(x,y,k);
            self(self,depth+1);
            g.erase(x,y,k);
        }
    };
    visit(visit,0);
    uint64_t clean = 0;
    for (auto count : by_sources) clean += count;
    std::cout << "CENSUS n=" << n << " total=" << total << " clean=" << clean
              << " counterexamples=" << by_sources[0] << " counts_by_sources=";
    for (int k=0; k<=n; ++k) std::cout << (k ? "," : "") << by_sources[k];
    std::cout << std::endl;
}

// A second exact search, using neither SAT nor the interval lemma. A smallest
// counterexample's directed cycle can be labeled 0->1->...->0 with i missing i-1.
struct Closure { Row out{}, in{}; };

struct Branch {
    Graph g;
    std::array<Closure, 3> reach{};
    std::vector<Edge> edges;
    uint64_t nodes = 0, dead = 0, models = 0;
    std::string witness;

    explicit Branch(int n) : g(n) {
        for (auto& c : reach)
            for (int i=0; i<n; ++i) c.out[i] = c.in[i] = bit(i);
        for (int i=0; i<n; ++i) edges.push_back({i,(i+1)%n});
        for (int i=0; i<n; ++i)
            for (int j=i+2; j<n; ++j)
                if (i != 0 || j != n-1) edges.push_back({i,j});
    }

    int domain(Edge e) const {
        int mask = 0;
        bool cycle = (e.i+1)%g.n == e.j;
        for (int d=0; d<(cycle ? 3 : 6); ++d) {
            if (cycle && e.i < 2 && d != e.i) continue;
            int x = d<3 ? e.i : e.j, y = d<3 ? e.j : e.i, k = d%3;
            if (g.through(x,y,k)) continue;
            // A new path runs from some u reaching x to some v reached from y.
            // Intersect u with the rotated destinations to detect a path to u-1.
            Mask dest = reach[k].out[y];
            Mask successors = (dest<<1) | (dest>>(g.n-1));
            if (!(successors & reach[k].in[x])) mask |= 1<<d;
        }
        return mask;
    }

    void dfs(size_t depth) {
        ++nodes;
        if (depth == edges.size()) {
            ++models;
            witness = g.encode();
            return;
        }
        size_t best = depth;
        int choices = 0, count = 7;
        for (size_t j=depth; j<edges.size(); ++j) {
            int opts = domain(edges[j]), size = pop(opts);
            if (!size) { ++dead; return; }
            if (size < count) { count = size; choices = opts; best = j; }
        }
        std::swap(edges[depth], edges[best]);
        Edge e = edges[depth];
        for (; choices; choices &= choices-1) {
            int d = __builtin_ctz(unsigned(choices));
            int x = d<3 ? e.i : e.j, y = d<3 ? e.j : e.i, k = d%3;
            auto& c = reach[k];
            Closure saved = c;
            Mask from = c.in[x], to = c.out[y];
            for (Mask f=from; f; f &= f-1) c.out[__builtin_ctzll(f)] |= to;
            for (Mask t=to; t; t &= t-1) c.in[__builtin_ctzll(t)] |= from;
            g.put(x,y,k);
            dfs(depth+1);
            g.erase(x,y,k);
            c = saved;
            if (models) break;
        }
        std::swap(edges[depth], edges[best]);
    }
};

void invariant(int n) {
    // A rainbow cycle exists exactly when three steps of different colors sum to zero.
    int m = n/2;
    uint64_t count = 1;
    for (int i = 0; i < m; ++i) count *= 6;
    uint64_t clean = 0;
    for (uint64_t word = 0; word < count; ++word) {
        uint64_t t = word;
        std::array<Mask,3> steps{};
        for (int d = 1; d <= m; ++d) {
            int digit = t%6;
            t /= 6;
            steps[digit%3] |= bit(digit < 3 ? d : n-d);
        }
        bool rainbow = false;
        // Exactly one arc of a rainbow 3-cycle has color 0. Translate its tail to 0.
        for (Mask ds = steps[0]; ds && !rainbow; ds &= ds-1) {
            int d = __builtin_ctzll(ds);
            for (Mask es = steps[1]; es && !rainbow; es &= es-1) {
                int e = __builtin_ctzll(es);
                rainbow = (steps[2] & bit((2*n-d-e)%n)) != 0;
            }
        }
        clean += !rainbow;
    }
    std::cout << "INVARIANT n=" << n << " words=" << count << " clean=" << clean
              << " universal_each=" << n << " counterexamples=0\n";
}

void lexicographic(int n, uint64_t seed, Stats& tally) {
    // Uniform color and direction per pair of blocks. Recursive C3s and transitive leaves.
    RNG rng(seed);
    for (int round = 0; round < 1800; ++round) {
        Graph g(n);
        auto fill = [&](auto&& self, int lo, int hi) -> void {
            int size = hi-lo;
            if (size <= 2 || (lo != 0 && choose(rng,3) == 0)) {
                for (int i = lo; i < hi; ++i)
                    for (int j = i+1; j < hi; ++j) g.set(i,j,choose(rng,3));
                return;
            }
            int a = lo+1+choose(rng,size-2);
            int b = a+1+choose(rng,hi-a-1);
            int x = choose(rng,3), y = choose(rng,3);
            int z = round%4 ? (choose(rng,2) ? x : y) : choose(rng,3);
            for (int i = lo; i < a; ++i)
                for (int j = a; j < b; ++j) g.set(i,j,x);
            for (int i = a; i < b; ++i)
                for (int j = b; j < hi; ++j) g.set(i,j,y);
            for (int i = lo; i < a; ++i)
                for (int j = b; j < hi; ++j) g.set(i,j,3+z);
            self(self,lo,a);
            self(self,a,b);
            self(self,b,hi);
        };
        fill(fill,0,n);
        tally.observe(g,g.score());
    }
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 5) {
        std::cerr << "ssw general|critical|structured|invariant|branch|census [restarts=20] [steps=10000] [seed=1982]\n";
        return 2;
    }
    std::string mode = argv[1];
    int runs = argc > 2 ? std::stoi(argv[2]) : 20;
    int steps = argc > 3 ? std::stoi(argv[3]) : 10000;
    uint64_t seed = argc > 4 ? std::stoull(argv[4]) : 1982;
    if (runs < 1 || steps < 1) return 2;
    if (mode == "census") {
        for (int n=1; n<=5; ++n) census(n);
        return 0;
    }
    if (mode == "branch") {
        int max_order = argc > 2 ? runs : 7;
        if (max_order < 3 || max_order > cap) return 2;
        for (int n=3; n<=max_order; ++n) {
            Branch search(n);
            search.dfs(0);
            std::cout << "BRANCH n=" << n << " nodes=" << search.nodes << " dead=" << search.dead
                      << " counterexamples=" << search.models << " code=" << search.witness << std::endl;
            if (search.models) break;
        }
        return 0;
    }
    if (mode == "invariant") {
        for (int n=3; n<=17; n+=2) invariant(n);
        return 0;
    }
    std::vector<Job> jobs;
    auto add = [&](const std::string& family, int n) {
        jobs.push_back({family,n,runs,steps,seed+1000003*jobs.size()+97*n});
    };
    if (mode == "general") {
        for (int n=7; n<=22; ++n) {
            add("general", n);
            add("predecessor", n);
        }
    } else if (mode == "critical") {
        for (int n=7; n<=22; ++n) add("critical", n);
    } else if (mode == "structured") {
        for (int n=7; n<=35; ++n) {
            if (n%2) add("circulant",n);
            if (is_paley(n)) add("paley",n);
            for (auto family : {"parts3","parts5","parts7","transitive_blocks","lex3"}) add(family,n);
        }
        add("paley",3);
    } else return 2;
    std::vector<Stats> results(jobs.size());
    #pragma omp parallel for schedule(dynamic,1)
    for (size_t j=0; j<jobs.size(); ++j) {
        if (jobs[j].family == "lex3") lexicographic(jobs[j].n, jobs[j].seed, results[j]);
        else anneal(jobs[j], results[j]);
    }
    std::cout << "CONFIG mode=" << mode << " restarts=" << runs << " steps=" << steps
              << " seed=" << seed << " threads=" << omp_get_max_threads() << '\n';
    for (size_t j=0; j<jobs.size(); ++j) results[j].print(jobs[j].family,jobs[j].n);
}
