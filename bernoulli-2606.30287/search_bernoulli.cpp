// g++ -std=c++17 -O3 -fopenmp search_bernoulli.cpp -lgmpxx -lgmp -o search_bernoulli
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using I = long;
using Weights = std::vector<I>;
using Ranks = std::array<unsigned, 19>;
using Ratio = std::pair<I, I>;
using Engine = std::mt19937_64;
constexpr I scale = 1000000;
constexpr unsigned base_seed = 260630287;

Ratio reduced(I a, I b) {
    I g = std::gcd(a, b);
    return {a/g, b/g};
}

struct Law {
    I a, b;
    mpz_class denominator, target;
    std::vector<mpz_class> mass;
    Law(Ratio p, int m) : a(p.first), b(p.second), mass(m+1) {
        mpz_ui_pow_ui(denominator.get_mpz_t(), b, m);
        target = (denominator/b)*a;
        mpz_ui_pow_ui(mass[0].get_mpz_t(), b-a, m);
        for (int k=1; k<=m; ++k) mass[k] = (mass[k-1]/(b-a))*a;
    }
    I cutoff(I total) const {
        return I(((__int128)a*total+b-1)/b);
    }
    mpz_class numerator(const Ranks& ranks) const {
        mpz_class result = 0;
        for (unsigned k=0; k<mass.size(); ++k)
            mpz_addmul_ui(result.get_mpz_t(), mass[k].get_mpz_t(), ranks[k]);
        return result;
    }
};

struct Subset { I sum; int size; };

std::vector<Subset> half(const Weights& w, int start, int stop) {
    std::vector<Subset> subsets = {{0,0}};
    subsets.reserve(1u << (stop-start));
    for (int i=start; i<stop; ++i) {
        int n = subsets.size();
        for (int j=0; j<n; ++j)
            subsets.push_back({subsets[j].sum+w[i], subsets[j].size+1});
    }
    std::sort(subsets.begin(), subsets.end(), [](Subset x, Subset y){return x.sum < y.sum;});
    return subsets;
}

Ranks ranks_above(const Weights& w, I threshold) {
    int m = w.size(), mid = m/2;
    auto left = half(w, 0, mid), right = half(w, mid, m);
    int pos = right.size();
    Ranks eligible{}, ranks{};
    for (auto x : left) {
        while (pos && right[pos-1].sum+x.sum >= threshold)
            ++eligible[right[--pos].size];
        for (int j=0; j<=m-mid; ++j)
            ranks[j+x.size] += eligible[j];
    }
    return ranks;
}

Weights starting_weights(int m, int kind, Engine& rng) {
    Weights w(m);
    int active = 1 + rng()%m;
    I small = 1+rng()%3000;
    double ratio = 1.0 + (rng()%1000)/700.0;
    for (int i=0; i<m; ++i) {
        switch (kind%7) {
            case 0: w[i] = i<active ? scale : small; break;
            case 1: w[i] = 1+rng()%scale; break;
            case 2: w[i] = std::max(1L, std::lround(scale*std::pow(ratio,-i))); break;
            case 3: w[i] = i<active ? scale+I(rng()%81)-40 : 1+rng()%60; break;
            case 4: w[i] = 1 + (rng()%9)*small; break;
            case 5: w[i] = std::max(1L, std::lround(scale*std::exp(-double(rng()%12000)/1000))); break;
            default: w[i] = scale + I(rng()%(scale/3)); break;
        }
    }
    return w;
}

// With the other coordinates fixed, both types of subsets switch at an
// explicit rational value of w[i]. Test integer neighbors of that wall.
void move_to_wall(Weights& w, const Law& law, Engine& rng) {
    int i = rng()%w.size();
    I other = 0, subset = 0;
    for (unsigned j=0; j<w.size(); ++j) if (int(j)!=i) {
        other += w[j];
        if (rng()%law.b < static_cast<unsigned long>(law.a)) subset += w[j];
    }
    __int128 num;
    I den;
    if (rng()%2) {
        num = (__int128)law.a*other - (__int128)law.b*subset;
        den = law.b-law.a;
    } else {
        num = (__int128)law.b*subset - (__int128)law.a*other;
        den = law.a;
    }
    if (num>0 && num/den<1000000000000L) {
        w[i] = std::max(1L, I(num/den)+I(rng()%3)-1);
    } else {
        w[i] = std::max(1L, w[i]+I(rng()%(scale/3))-scale/6);
    }
}

bool focus(Ratio p) {
    return p==Ratio(1,3) || p==Ratio(1,4) || p==Ratio(1,5)
        || p==Ratio(2,7) || p==Ratio(3,10) || p.second>48;
}

struct Best {
    bool found = false;
    mpz_class numerator;
    Weights weights;
    void consider(const mpz_class& n, const Weights& w) {
        if (!found || n<numerator) {
            found = true; numerator = n; weights = w;
        }
    }
};

template<class Row> std::string csv(const Row& v) {
    std::ostringstream out;
    for (unsigned i=0; i<v.size(); ++i) { if (i) out << ','; out << v[i]; }
    return out.str();
}

std::string fraction(const mpz_class& a, const mpz_class& b) {
    mpq_class q(a,b);
    q.canonicalize();
    return q.get_str();
}

std::string search(int m, const std::vector<Ratio>& grid, int steps) {
    Engine rng(base_seed+m);
    std::ostringstream out;
    Best best_overall_light;
    mpq_class best_gap;
    Ratio best_p{};
    long total = 0, light_total = 0, negatives = 0;
    for (auto p : grid) {
        Law law(p,m);
        Best best, light, local;
        long seen = 0, light_seen = 0;
        auto evaluate = [&](const Weights& w, bool update_local) {
            I threshold = law.cutoff(std::accumulate(w.begin(),w.end(),0L));
            Ranks ranks = ranks_above(w,threshold);
            mpz_class numerator = law.numerator(ranks);
            ++seen;
            long generation = seen-(2+3*m);
            if (p==Ratio(3,10) && (generation==5 || generation==10 ||
                                   generation==20 || generation==25)) {
                out << "spot m=" << m << " p=" << law.a << '/' << law.b
                    << " generation=" << generation << " w=" << csv(w)
                    << " probability=" << fraction(numerator,law.denominator) << '\n';
            }
            if (numerator < law.target) {
                ++negatives;
                out << "NEGATIVE m=" << m << " p=" << law.a << '/' << law.b
                    << " w=" << csv(w) << " gap=" << fraction(numerator-law.target,law.denominator) << '\n';
            }
            best.consider(numerator,w);
            if (ranks[1]==0) {
                ++light_seen;
                light.consider(numerator,w);
                if (update_local) local.consider(numerator,w);
            }
        };
        Weights dictator(m,1);
        dictator[0] = law.b*m;
        evaluate(dictator,false);
        // If m*p <= 1 the heaviest singleton itself proves the bound.
        // Still evaluate structured and unstructured vectors for each such pair.
        int rounds = m*law.a>law.b ? steps*(focus(p)?3:1) : 30;
        for (int active=1; active<=m; ++active) {
            for (I tiny : {1L,17L,10000L}) {
                Weights w(m,tiny);
                std::fill(w.begin(),w.begin()+active,scale);
                evaluate(w,true);
            }
        }
        for (int j=0; j<rounds; ++j) {
            if (j%37==0) local = Best{};
            Weights w;
            if (j%5 && local.found) {
                w = local.weights;
                move_to_wall(w,law,rng);
                if (j%7==0) move_to_wall(w,law,rng);
            } else {
                w = starting_weights(m,j/5+j%5,rng);
            }
            evaluate(w,true);
        }
        total += seen; light_total += light_seen;
        if (!best.found || best.numerator>law.target) throw std::logic_error("dictator sanity check");
        if (light.found) {
            mpq_class gap(light.numerator-law.target,law.denominator);
            gap.canonicalize();
            if (!best_overall_light.found || gap<best_gap) {
                best_gap=gap; best_overall_light=light; best_p=p;
            }
        }
        if (focus(p)) {
            out << "bias m=" << m << " p=" << law.a << '/' << law.b << " probes=" << seen
                << " light=" << light_seen << " min_gap=" << fraction(best.numerator-law.target,law.denominator);
            if (light.found) out << " light_gap=" << fraction(light.numerator-law.target,law.denominator)
                                 << " w=" << csv(light.weights);
            out << '\n';
        }
    }
    out << "hunt m=" << m << " biases=" << grid.size() << " probes=" << total
        << " light=" << light_total << " negatives=" << negatives;
    if (best_overall_light.found)
        out << " best_light_gap=" << best_gap << " p=" << best_p.first << '/' << best_p.second
            << " w=" << csv(best_overall_light.weights);
    out << '\n';
    return out.str();
}

int main(int argc, char** argv) {
    int steps = argc>1 ? std::stoi(argv[1]) : 400;
    if (steps<=0) return 2;
    std::map<Ratio,bool> biases;
    for (I b=3; b<=48; ++b) for (I a=1; a*3<=b; ++a) biases[reduced(a,b)] = true;
    for (I d : {10L,100L,1000L,10000L,1000000L,1000000000L,1000000000000L}) {
        biases[reduced(d-3,3*d)] = true;
        if (d>=100) biases[reduced(d+4,4*d)] = true;
    }
    std::vector<Ratio> grid;
    for (auto item : biases) grid.push_back(item.first);
    std::vector<std::string> logs(19);
    #pragma omp parallel for schedule(dynamic,1)
    for (int m=2; m<=18; ++m) logs[m] = search(m,grid,steps);
    std::cout << "C++ seed=" << base_seed << "+m steps=" << steps << " biases=" << grid.size() << '\n';
    for (const auto& log : logs) std::cout << log;
}
