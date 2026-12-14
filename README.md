# 15×15 freestyle Gomoku: Black wins in at most 81 plies

**Authors:** [Muhan Zhang](https://github.com/ricolalemon) & OpenAI Codex (AI co-author) · [Contributions](AUTHORS.md)

[Download the verified ZIP](https://github.com/ricolalemon/gomoku-15x15-lean/releases/download/v1.0.0/gomoku-15x15-lean-v1.0.0.zip) · [Lean theorems](proof/Victory.lean) · [129-line C++ checker](proof/plain.cpp) · [中文说明](README.zh-CN.md)

Black can open at **H8**, the centre of an empty 15×15 board, and force a win in at most **81 moves counting both players**. If White's first reply is anywhere except H7, G8, I8 or H9, Black can win by move **59**.

Either player wins immediately with five or more consecutive stones horizontally, vertically or diagonally. There are no forbidden moves, swaps or passes. A full board without a winner is a draw. This weak solution gives upper bounds for a strategy from the empty board.

## Verify it yourself

Two implementations replay the same [strategy](proof/plain.p.xz) offline on a CPU. Choose one of the following checks, starting with a fresh copy each time.

Start with the ZIP above or clone this repository:

```sh
git clone --branch v1.0.0 --depth 1 https://github.com/ricolalemon/gomoku-15x15-lean.git
cd gomoku-15x15-lean/proof
```

**Option A · just C++** (POSIX, xz, C++17):

```sh
xz -dk plain.p.xz
c++ -std=c++17 -O3 -DNDEBUG plain.cpp -o plain
./plain ALL plain.p
```

Require exit 0, `guaranteed_by=81` and `VERIFIED EMPTY BOARD BLACK WIN`.

**Option B · Lean and C++** (use a separate clean copy). On Linux x86-64 use Lean 4.33.0, Python 3.10+ with lzma, C++17 and binutils. See the [toolchain instructions](proof/README.md).

```sh
sha256sum -c SHA256SUMS
python3 -BSO -u build.py all --jobs 4
```

Require exit 0 and `PASS 15x15 FREESTYLE H8: BLACK FORCES FIVE IN AT MOST 81 TOTAL PLIES`. On our CPU server this took 134 seconds, including 36 seconds for C++. [Reproduction and negative tests](audit/README.md)

## What is checked?

- The [game definition](proof/Board.lean) uses two coordinates, alternating turns and both players' wins. Its equivalence to the indexed model is proved in Lean.
- [Victory.lean](proof/Victory.lean) proves the result from the empty board and with H8 fixed. All 224 legal first replies are covered by [35 symmetry classes](proof/replies35.csv).
- [Rates.lean](proof/Rates.lean) and [the final theorems](proof/Victory.lean) give tighter bounds for different replies. Each entry below counts distinct White moves covered by that deadline, cumulatively.

| Win by total move | 29 | 35 | 39 | 43 | 59 | 81 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| White replies covered | 136 | 200 | 208 | 216 | 220 | 224 |

In the [example game](proof/example81.csv), Black plays N13 on move 79, threatening both N9 and N14. White blocks N9 and Black wins on N14. The [proof guide](proof/PROOF.md) explains how the checkers handle every White response, including counterthreats.

**Trust boundary.** General lemmas use only standard Lean axioms or a subset. The final Lean theorems also depend on 35 closed `native_decide` computations, one per class. Those evaluations rely on Lean's compiler and runtime. [Full axiom report](audit/axioms.log) · [C++ replay](audit/cpp.log)

## Related work

[Allis and collaborators](https://cdn.aaai.org/Symposia/Fall/1993/FS-93-02/FS93-02-001.pdf) reported a first-player win for Go-Moku. [Allis's thesis, §5.5.4](https://www.renju.se/rif/proof/chap5.pdf) also describes a checking program. A separate [Lean project](https://github.com/xingmengqaq/infinite-gomoku-lean) concerns the infinite board. This repository gives the full 15×15 strategy, explicit move bounds and two ways to check them.

**Release integrity:** [SHA-256](SHA256SUMS) applies to the named ZIP attached to [v1.0.0](https://github.com/ricolalemon/gomoku-15x15-lean/releases/tag/v1.0.0). Its contents match [proof/](proof/).
