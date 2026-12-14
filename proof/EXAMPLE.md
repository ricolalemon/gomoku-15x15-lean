# One line and 35 reply classes

The two CSV files summarize a replay of the strategy.
Rows are 1 through 15 and columns A through O, including I.

In example81.csv the first three moves are H8 H9 G9. Black's move at ply 79
(40th Black turn) at N13 leaves N9 and N14 available. White
blocks N9; on ply 81 Black makes N10 through N14. No earlier move in
the example gives either colour a five. The column tapeOffset is the
zero-based offset into plain.p for literal Black moves, including 0
for H8. White moves and the implicit final Black move have no offset.

Each row of replies35.csv describes a D4 representative after H8.
Multiplicity is its number of physical White replies. Sum: 224.
explicitNodes counts encoded Black moves after White's first reply.
boundTotalPlies counts all plies including H8, White's reply, and
the implicit tactical finish. This is the bound for the recorded strategy.

To regenerate, after a successful full build, from the same directory:

    python3 -IBSO trace81.py
    c++ -std=c++17 -O3 trace.cpp -o trace
    ./trace ALL plain.p > trace81.log
    mkdir fresh
    cd fresh
    python3 -IBSO ../example81.py ../trace81.log ../plain.p
    cmp example81.csv ../example81.csv
    cmp replies35.csv ../replies35.csv

Require success for every command. trace81.py instruments plain.cpp to
record moves along one branch. example81.py checks the coordinates, winning
line and byte offsets. Rates.lean and Victory.lean prove the per-reply
bounds across the full strategy.
