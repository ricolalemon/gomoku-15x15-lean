# 15×15 自由规则五子棋：黑先天元，最迟第 81 手胜

**作者：[Muhan Zhang](https://github.com/ricolalemon) 与 OpenAI Codex（AI 共同作者）** · [贡献说明](AUTHORS.md) · [English](README.md)

黑先下 H8，面对全部 224 种合法白首应，黑有策略在双方合计 81 手以内获胜。如果白第一手不在天元上下左右四个相邻点，黑还可以在 59 手内获胜。

任一方沿横、竖或两种斜向连成至少五子即胜。无禁手、无交换、不停着，满盘无五为和棋。这是从空盘出发的弱解，手数均为所给策略的上界。

## 如何复验

下载 [v1.0.0 的验证包](https://github.com/ricolalemon/gomoku-15x15-lean/releases/download/v1.0.0/gomoku-15x15-lean-v1.0.0.zip)，解压后进入含 `build.py` 的目录。克隆仓库的读者请进入 `proof/`。两种方式任选其一；如果两个都要跑，请用两份干净的副本。

**只用 C++**：需 POSIX、xz 和 C++17 编译器。

```sh
xz -dk plain.p.xz
c++ -std=c++17 -O3 -DNDEBUG plain.cpp -o plain
./plain ALL plain.p
```

要求退出码为 0，并出现 `guaranteed_by=81` 和 `VERIFIED EMPTY BOARD BLACK WIN`。

**完整复验**：Linux x86-64、官方 Lean 4.33.0、含 lzma 的 Python 3.10+、C++17 和 binutils。详见 [中文指南](proof/QUICKSTART_ZH.md)。

```sh
sha256sum -c SHA256SUMS
python3 -BSO -u build.py all --jobs 4
```

两套实现都验证 81 手上界。Lean 还证明了 [二维规则](proof/Board.lean) 与格号模型等价、白首应的对称归类和更细的 [分级手数界](proof/Rates.lean)。[最终定理](proof/Victory.lean) 额外依赖 35 次 `native_decide` 原生计算，需信任 Lean 编译器和运行时。[实际公理清单](audit/axioms.log) 与 [复验记录](audit/README.md) 可供核查。

在 [81 手示例](proof/example81.csv) 中，黑第 79 手 N13 留下 N9 和 N14 两个胜点。白封 N9 后，黑在 N14 连成五子。[证明指南](proof/PROOF.md) 解释了如何覆盖所有白方应手，包括白方的反击。

## 相关工作

[Allis 等](https://cdn.aaai.org/Symposia/Fall/1993/FS-93-02/FS93-02-001.pdf) 报告了五子棋的先手必胜结果，[Allis 的博士论文 §5.5.4](https://www.renju.se/rif/proof/chap5.pdf) 也介绍了检查程序。另有 [无限棋盘的 Lean 证明](https://github.com/xingmengqaq/infinite-gomoku-lean)。本项目公开了 15×15 有限棋盘的完整胜法、分级手数上界与两套复验程序。
