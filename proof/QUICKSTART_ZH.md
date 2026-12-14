# 15×15 自由五子棋：黑先必胜的 Lean 4 证明

**Muhan Zhang 与 OpenAI Codex（AI 共同作者）**

从空盘黑先下 H8，面对所有合法白着，黑有策略在**双方合计最多 81 手**内获胜。任一方沿横、竖或两种斜向连成至少五子即胜。无禁手、无交换、不停着，满盘无五为和棋。

## 复验

在 Linux x86-64 上使用 Python 3.10 或以上版本（需标准库 lzma）、C++17、binutils 和官方 Lean 4.33.0。将该版本的 lean 和 leanc 放到 PATH。解压到新目录，运行：

    sha256sum -c SHA256SUMS
    python3 -BSO -u build.py all --jobs 4

要求退出码为零，且最后一行明确报告黑在 81 手内必胜。可改用 --jobs 1 降低占用。无需 GPU、搜索引擎、权重或网络服务。程序不会加载预先编译好的项目库；请只在可信的干净环境中构建。

每种入口请用一份新解压的目录。只想直接检查胜负和手数界：用 cpp 替代 all，只需 Python 和 C++；只复验形式化证明用 lean；只跑 16 个小例用 smoke，此模式**不证明空盘**。sources 只生成可读分片源文件。亦可只取 plain.cpp 和 plain.p.xz，按 README.md 的三行命令复验，无需 Python 或 Lean。

## 直接读二维结论

Board.lean 独立用行和列描述棋盘、合法着与胜负。零起点坐标 (7,7) 即 H8。G15.Board.force_iff 证明它与一维编号下的胜负谓词等价。Victory.lean 的 G15.board_win 是空盘 81 手黑胜；G15.board_h8 是固定 H8、轮白、剩余 80 手黑胜。

对 224 个不同白首应，Lean 给出的累计上界是：136 个在 29 手内，200 个在 35 手内，208 个在 39 手内，216 个在 43 手内，220 个在 59 手内，全部在 81 手内。每个数量对应所给策略在该期限内能覆盖的不同白首应。G15.outside_cross 证明除 H7、G8、I8、H9 外都不超过 59 手。Rates.lean 通过调整计时检查各类期限，盘面不变。

example81.csv 演示一条恰走到 81 手的变化，replies35.csv 给出各对称类的界；复现见 EXAMPLE.md。两张表均由棋谱回放生成。

## 读证明

1. Game.lean 规定合法落子、成五和有界策略。Value.lean 写出轮到黑时存在一手、轮到白时须覆盖每一手的递归胜负定义；满盘无五不算黑胜。
2. CheckTree.lean 和 Piece.lean 证明：只要数据被接受，就存在对应的黑胜策略。Threat.lean、Fork.lean、Required.lean 证明每个省略应手的棋理和白方反杀检查。
3. Grid.lean 和 Reps.lean 在内核中证明 224 个白首应由 35 类覆盖。Victory.lean 中的 G15.black_wins_in_81 是手数界，G15.black_wins 对应普通棋局，G15.h8_wins 明示第一着。G15.h8_forces_win 则直接断言黑已下 H8、现在轮白、再用至多 80 手可胜。
4. 正式证明的通用引理只依赖 Lean 标准公理。计算庞大棋谱时每个分片使用一次 native_decide，总定理另有 35 个可复算的原生求值公理。原生计算依赖 Lean 编译器和运行时。可检查构建输出 logs/Victory.log；audit.py 核对名称集合。独立 C++ 入口不依赖 Lean，同时复核胜负与 81 手上界。leanchecker --fresh Victory 另可重放声明，但不会重算原生判定。

## 相关工作

Allis 等报告了五子棋先手必胜的结果，Allis 的博士论文也介绍了检查程序。另有工作用 Lean 证明了无限棋盘上的黑胜。本项目给出 15×15 有限棋盘的完整策略、手数上界和可复验的证明。文献见 README.md，棋谱格式和各步证明见 PROOF.md。
