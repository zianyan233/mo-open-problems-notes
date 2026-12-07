"""Independent exact checks. Uses only Python's standard library."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import subprocess


def subsets(items):
    return (s for k in range(1, len(items) + 1) for s in combinations(items, k))


def moves(p):
    # Work with occurrences and re-sort the entire successor.
    for i, j in combinations(range(len(p)), 2):
        rest = list(p)
        a = rest.pop(j)
        if a > p[i]:
            rest.append(a - p[i])
        yield tuple(sorted(rest))


@cache
def is_p(p):
    return not any(is_p(q) for q in moves(p))


def augmented(p, n):
    return tuple(sorted((*p, n))) if n else p


def cpp(*args):
    exe = Path(__file__).resolve().parent / "game_search"
    return subprocess.check_output([exe, *map(str, args)], text=True)


def check_positions():
    six = (1, 2, 4, 8, 16, 32)
    assert all(is_p(t) for t in subsets(six))
    bad = [t for t in subsets((*six, 64)) if not is_p(t)]
    print("N subsets of the seven powers:", bad)
    five = (1, 2, 8, 16, 64)
    assert {q for q in moves(five) if is_p(q)} == {(1, 2, 8, 16, 63)}
    assert all(is_p(t) for t in subsets(five) if len(t) < 5)
    for k in range(1, 5):
        for a in combinations_with_replacement(range(1, 9), k):
            # A row tests all 10 values of the added entry, including zero.
            fields = cpp("rowdata", 9, *a).split()
            start, period = int(fields[5]), int(fields[7])
            word = fields[8].replace("|", "")
            for n in range(10):
                index = start + (n-start) % period if period and n >= start else n
                assert (word[index] == "P") == is_p(augmented(a, n)), (a, n)
    print("Independent move recursion agrees on 4,940 marked positions (repetitions included).")
    for a, b in combinations_with_replacement(range(1, 65), 2):
        if a % 2 or b % 2:
            predicted = a % 2 == b % 2
        else:
            predicted = is_p((a//2, b//2))
        assert is_p((1, a, b)) == predicted
    print("Anchored triple formula agrees for all 1 <= a <= b <= 64.")


def check_census():
    n = 16
    good = bytearray(1 << n)
    good[0] = 1
    counts = [0] * (n + 1)
    for mask in range(1, 1 << n):
        bits = [1 << i for i in range(n) if mask & (1 << i)]
        if all(good[mask ^ bit] for bit in bits):
            t = tuple(bit.bit_length() for bit in bits)
            good[mask] = is_p(t)
            counts[len(t)] += good[mask]
    actual = list(map(int, cpp("census", n).splitlines()[-1].split()[-1].split(",")))
    assert actual == [c for c in counts if c]
    print("Independent census of all 65,535 nonempty subsets of [1,16]:", actual)


def certificate(seed, left, right):
    # Verify a common period by comparing the ENTIRE finite state at two
    # specified offsets. No period estimate or C++ code enters this check.
    m = max(seed)
    roots = tuple(subsets(seed))
    assert all(is_p(p) for p in roots)
    children = {}

    def close(p):
        if p in children:
            return
        children[p] = set(moves(p))
        for q in children[p]:
            close(q)

    for p in roots:
        close(p)
    values = {p: bytearray(is_p(augmented(p, n)) for n in range(m+1)) for p in children}
    stop = right + m
    for p in sorted(children, key=sum):
        row = values[p]
        child_rows = [values[q] for q in children[p]]
        steps = tuple(set(p))
        for n in range(m+1, stop):
            row.append(not (any(c[n] for c in child_rows) or any(row[n-d] for d in steps)))
    assert left >= 1 and right > left
    assert all(v[left:left+m] == v[right:right+m] for v in values.values())
    if seed == (3, 4):
        assert all(values[seed][n] == (n % 8 in (0, 6)) for n in range(stop))
    if seed == (1, 6, 8):
        assert all(values[seed][n] for n in range(left, right) if n % 48 in (24, 40))
    period = right-left
    passes = lambda n: all(values[p][n] for p in roots)
    early = [n for n in range(m+1, left) if passes(n)]
    residues = sorted(n % period for n in range(left, right) if passes(n))
    print(f"Seed {seed}, {len(children)} base rows, equal windows at {left} and {right}, width {m}")
    print(f"  larger extensions before window: {early}")
    print(f"  {len(residues)} extension residues modulo {period}: {residues}")
    return early, residues


def main():
    check_positions()
    check_census()
    # The singleton row for 3 has period 6 and the singleton row for 4
    # period 8, so 24 also certifies the row for the pair (3,4).
    certificate((3, 4), 5, 29)
    early, residues = certificate((1, 6, 8), 24, 72)
    assert not early and not residues
    assert all(not all(is_p(augmented(p, n)) for p in subsets((1, 6, 8)))
               for n in (2, 3, 4, 5, 7))
    early, residues = certificate((1, 6, 20), 191, 10271)
    assert early == [80] and not residues
    early, residues = certificate((1, 2, 4, 8), 14, 62)
    assert not early and residues == [0, 16, 32]
    early, residues = certificate((1, 2, 4, 8, 16), 635, 7355)
    assert len(residues) == 113 and 672 in residues and 0 not in residues
    print("All independent checks passed.")


if __name__ == "__main__":
    main()
