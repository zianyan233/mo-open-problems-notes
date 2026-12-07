#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

build() {
    g++ -std=c++20 -O3 -march=native -DNDEBUG -Wall -Wextra -Wpedantic game_search.cpp -o game_search
}
examples() {
    ./game_search family 1 2 4 8 16 32
    ./game_search family 1 2 4 8 16 32 64
    ./game_search position 1 2 4 8 16 32
    ./game_search replies 1 2 4 8 16 32
    ./game_search position 1 2 8 16 64
    ./game_search family 1 2 128 256
    ./game_search family 1 4 16 64 256
    ./game_search family 1 2 4 8 32 80
    ./game_search family 5 13 193
    ./game_search family 1 2 6 24 120
    ./game_search family 1 2 8 64 1024
    ./game_search family 1 2 4 16 256
    ./game_search family 1 2 4 8 16 6720
    ./game_search slice 65536 1 2 256
}
census() {
    ./game_search list 176 6
}
extensions() {
    ./game_search extensions 512 1 6 8
    ./game_search row 512 3 4
    ./game_search row 512 1 6 8
    ./game_search extensions 65536 1 6 20
    ./game_search extensions 65536 1 2 4 8
    ./game_search extensions 65536 1 2 4 8 16
    ./game_search stream 65536 1 2 4 8 16
    ./game_search near 2000000 1 2 4 8 16 32
    ./game_search slice 247808 1 2 4 8 16 32
}
large() {
    ./game_search stream 50000000 1 2 4 8 16 32
}
checks() {
    PYTHONDONTWRITEBYTECODE=1 python3 verify.py
}
export PYTHONDONTWRITEBYTECODE=1
case "${1:-all}" in
    all) build; examples; census; extensions; large; checks ;;
    build|examples|census|extensions|large|checks) "$1" ;;
    *) echo "usage: bash reproduce.sh [all|build|examples|census|extensions|large|checks]" >&2; exit 2 ;;
esac
