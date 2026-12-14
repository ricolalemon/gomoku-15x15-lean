# Finite freestyle Gomoku: an independently replayable strategy and a Lean 4 proof

**Muhan Zhang & OpenAI Codex (AI co-author)**

**Result.** From the empty 15×15 board Black can play H8 and force a win
within 81 total plies. Either colour wins as soon as it has five or more
consecutive stones in a row, column or diagonal. No swap, pass or forbidden
moves. A full non-winning board is a draw. The bound is for the
strategy supplied here, counting both players' moves.

The package contains a complete strategy and two ways to replay it:
a standalone 129-line C++ checker and a Lean 4 proof. Both run offline on a CPU.

## Reproduce on Linux x86-64

Start in a fresh extraction for each of the following runs. Python 3.10+
with the standard library (including lzma); C++17 and POSIX for the small
checker. For Lean, put the official Lean 4.33.0 distribution's bin directory
on PATH (lean and leanc), with nm from binutils available. The exact compiler
commit is d8b18978322de05a8f3dba51ef03cf5461676c17. No Mathlib, Lake packages,
GPU, or network access at verification time. Use a case-sensitive filesystem.
If using elan, install the pinned version once before going offline.

    sha256sum -c SHA256SUMS
    python3 -BSO -u build.py all --jobs 4

The commands assume this directory contains the released sources only.
Use a clean environment and certified toolchain, not a preloaded library.
Set --jobs 1 for one job (the default), up to 8 on a suitable machine.
Allow several GB of free disk space and RAM. Heavy runs should use a
dedicated machine with cgroup limits. Require a matching manifest,
exit status zero and the final line:

    PASS 15x15 FREESTYLE H8: BLACK FORCES FIVE IN AT MOST 81 TOTAL PLIES

Other modes (one per fresh extraction):

    python3 -BSO -u build.py smoke
    python3 -BSO -u build.py lean --jobs 4
    python3 -BSO -u build.py cpp
    python3 -BSO -u build.py sources

Smoke builds the verification core and runs 16 small checks (not the full
game). Lean builds the full theorem and audits its axiom list. Cpp independently checks
both the game result and the 81-ply bound. Sources just materializes the Lean
pieces and the byte/split manifest for inspection. For the simplest direct
audit, only plain.cpp and plain.p.xz are needed:

    xz -dk plain.p.xz
    c++ -std=c++17 -O3 -DNDEBUG plain.cpp -o plain
    ./plain ALL plain.p

Require exit 0 and both lines:

    nodes=49648962 five=0 immediate=2819673530 fork=7566127165 max_explicit_ply=79 guaranteed_by=81
    VERIFIED EMPTY BOARD BLACK WIN

The opening byte 112 (zero-based row-major index of H8) is not counted in
nodes. The two omission counts are counts of implicit *replies* in this
encoding, not distinct board positions. 79 is the explicit depth;
the last implicit responses are included in guaranteed_by.

## Coordinate and graded results

Board.lean gives another rule specification. Coordinates r,c range from
0 to 14 individually. A run means that five pairs of coordinates
(r,c+i), (r+i,c), (r+i,c+i) or (r+i,c−i) are occupied, with explicit
endpoints. No step code, index table, line numbering or symmetry rule
occurs in this definition. Theorem Board.force_iff relates both bounded
outcomes for any horizon, side and occupancy. In particular, in Victory:

    G15.board_win : Board.Force 81 .black Board.blank Board.blank
    G15.board_h8  : Board.Force 80 .white (Board.add Board.blank 7 7) Board.blank

Rates.lean checks tighter deadlines on the very same data. The first
White moves are classified by their representative and cumulative deadline:

| Win by total ply | 29 | 35 | 39 | 43 | 59 | 81 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Distinct covered replies | 136 | 200 | 208 | 216 | 220 | 224 |

G15.rates counts the non-repeating lists; G15.replies_by_ply proves
the outcome for every member. G15.outside_cross gives a direct corollary:
after H8, every legal White move except H7, G8, I8 or H9 allows a win
by ply 59. For the four neighbouring replies the bound is 81. The
plain C++ checker independently covers the global 81-ply result. These
graded statements are in Lean. See EXAMPLE.md for a C++ trace and line.

## What Lean proves and trusts

Read Board.lean, Game.lean, Value.lean and Victory.lean first; see PROOF.md for the
bridge from the tactic to real play. The ordinary theorem is
G15.black_wins : ForceBlack 225 .black empty empty. The tighter result is
G15.black_wins_in_81 : ForceBlack 81 .black empty empty. The witness
for the first move is G15.h8_wins : FirstCenter. In the same recursive
semantics, G15.h8_forces_win : ForceBlack 80 .white (put empty 112) empty
fixes H8 and gives White the next turn. The first-turn symmetry
reduction covers all 224 replies by 35 classes. The final module depends
on all 35 generated parts.

General soundness, geometry, symmetry, and the game-semantic bridge use
only propext, Classical.choice and Quot.sound (or subsets). The closed
data checks use Lean 4.33.0 native_decide.
There is one additional compiler-backed Boolean axiom per part. Inspect
logs/Victory.log after the build: audit.py checks the exact names. This
trusts Lean's native evaluation, including compiler and runtime. The
shared library used for speed is freshly compiled only from Lean sources,
never the C++ checker. The small tests are not imported by Victory.

For example, W127.lean checks the H9 reply from the position after H8 H9.
Each module uses its own White index, byte slice and deadline from Rates.lean.
The generator in split.py instantiates piece_sound and joins the proved
states. Lean proves the game result for accepted data; the checksums and
byte comparisons separately identify the files used.

After a full Lean build one may also run:

    LEAN_PATH=. LEAN_NUM_THREADS=1 leanchecker --fresh -v Victory

This replays declarations in a fresh Lean environment; it does not rerun
the native computations or reduce the above trust assumptions.

## Related work

Allis, van den Herik and Huntjens reported a first-player win for
Go-Moku, including the variant where overlines win. Allis described a
checking program in his thesis. A separate Lean formalization covers the
infinite board. Here the moves and winning lines are restricted to 15×15.

- [Allis, thesis chapter 5, especially §5.5.4](https://www.renju.se/rif/proof/chap5.pdf)
- [Allis et al., Go-Moku and Threat-Space Search (1993)](https://cdn.aaai.org/Symposia/Fall/1993/FS-93-02/FS93-02-001.pdf)
- [Infinite Gomoku in Lean](https://github.com/xingmengqaq/infinite-gomoku-lean)

See QUICKSTART_ZH.md for a Chinese quick start. See also the literal
strategy details and proof obligations in PROOF.md.
