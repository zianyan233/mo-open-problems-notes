"""Check the C++ triangle against the original, ordered-coordinate recurrence."""
import argparse
import math
import subprocess
from pathlib import Path


def direct(n):
    grid = [[0] * (n + 1) for _ in range(n + 1)]
    for x, row in enumerate(grid):
        for y in range(n + 1):
            forbidden = set()
            for d in range(1, min(x, y) + 1):
                other = grid[x - d]
                if other[y] == row[y - d] == other[y - d]:
                    forbidden.add(other[y])
            color = 0
            while color in forbidden:
                color += 1
            row[y] = color
    return grid


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compare(grid, exe):
    n = len(grid) - 1
    # Include sizes on both sides of word boundaries. The pitch of the
    # reversed masks depends on the run size, not just on the test cell.
    for size in sorted({n, *(s for s in (0, 1, 62, 63, 64, 65, 127, 128, 129) if s <= n)}):
        output = subprocess.check_output([exe, str(size), str(size)], text=True)
        rows = [list(map(int, line.split()[1:])) for line in output.splitlines()
                if line.startswith("row ")]
        require(len(rows) == size + 1, f"missing rows for N={size}")
        for x, (index, *values) in enumerate(rows):
            require(index == x and values == grid[x][:x + 1], f"C++ mismatch N={size} x={x}")
    for x, row in enumerate(grid):
        for y, color in enumerate(row):
            require(color == grid[y][x], f"symmetry mismatch at {(x, y)}")
            require((color == 0) == ((x & y) == 0), f"zero-set mismatch at {(x, y)}")
    print(f"direct square [0,{n}]^2: {(n+1)**2} cells, C++ triangle, symmetry and zero set agree")


def probes(grid):
    n = len(grid) - 1
    diag = [grid[x][x] for x in range(n + 1)]
    prefix = []
    for c in diag:
        prefix.append(max(prefix[-1], c) if prefix else c)
    tests = {
        "T(x,y) <= D(x)": lambda x, y: diag[x],
        "T(x,y) <= D(y)": lambda x, y: diag[y],
        "T(x,y) <= max(D(x),D(y))": lambda x, y: max(diag[x], diag[y]),
        "T(x,y) <= max D(k), k <= y": lambda x, y: prefix[y],
        "T(x,y) <= D(x AND y)": lambda x, y: diag[x & y],
        "T(x,y) <= popcount(x AND y)": lambda x, y: (x & y).bit_count(),
    }
    for name, bound in tests.items():
        failure = next(((x, y, grid[x][y], bound(x, y)) for x in range(1,n+1)
                        for y in range(x) if grid[x][y] > bound(x, y)), None)
        print(f"{name}: first (x,y,T,bound) = {failure} within N={n}")


def oeis_table(sequence):
    url = f"https://oeis.org/A{sequence}/b{sequence}.txt"
    data = subprocess.check_output(["curl", "-fLsS", "--max-time", "30", url], text=True)
    return dict(tuple(map(int, line.split())) for line in data.splitlines()
                if line.strip() and not line.lstrip().startswith("#"))


def compare_oeis(grid, records):
    array = oeis_table(401735)
    for k, color in array.items():
        s = (math.isqrt(8*k+1)-1)//2
        x = k-s*(s+1)//2
        y = s-x
        require(max(x,y) < len(grid), "increase --limit to cover the OEIS array table")
        require(grid[x][y] == color, f"published array differs at index {k}")
    lines = records.read_text().splitlines()
    begin = next(i+1 for i,line in enumerate(lines) if line.startswith("color first_diagonal"))
    positions = {}
    for line in lines[begin:]:
        if not line[:1].isdigit():
            break
        c, first, *_ = map(int, line.split())
        positions[c] = first
    published = oeis_table(401737)
    for c, first in published.items():
        require(positions.get(c) == first, f"published first diagonal occurrence differs for {c}")
    print(f"A401735 b-file: {len(array)} array entries agree")
    print(f"A401737 b-file: {len(published)} first diagonal occurrences agree")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=256)
    parser.add_argument("--exe", type=Path, default=Path("scan_a401735"))
    parser.add_argument("--oeis-records", type=Path, metavar="RESULTS",
                        help="also compare with the two online OEIS b-files using this scan report")
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    square = direct(args.limit)
    compare(square, args.exe.resolve())
    probes(square)
    if len(square) > 7:
        for x,y in ((6,5),(7,4)):
            print(f"x={x} y={y} AND={x&y} XOR={x^y} T={square[x][y]}")
        for x,y in ((1,1),(3,2)):
            print(f"x={x} y={y} T(x,y)={square[x][y]} T(2x,2y)={square[2*x][2*y]}")
    if args.oeis_records:
        compare_oeis(square, args.oeis_records)
