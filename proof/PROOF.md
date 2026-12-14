# A reader's guide to the proof

## Rules and conclusion

Number rows/columns 0 through 14. Index 15r+c denotes (r,c).
The windows in Game.lean have step 1 (right), 14 (down-left), 15 (down),
or 16 (down-right). The last index must be <225 and the column test
prevents wraparound. Thus the set is exactly 2·15·11 + 2·11² = 572
windows. Six in a row contains a five. No passes, swaps, fouls or
one-sided Maker–Breaker assumption occur in the theorem.

Cells is a Boolean predicate; free requires a legal index and absence
of both colours. The recursion ForceBlack in Value.lean is bounded by
total plies still available: Black chooses, White is universal, play
stops on a win. Non-winning full boards are false even on a White turn:
existence of a legal reply is required. On every history from the
empty board, play ends as soon as either side has a five.

Wins d b w (d plies charged to the clock) is an inductive finite strategy.
A finishing move must be available and in time. Otherwise the new
Black move must have a nonempty set of White replies; all are safe from
White five and each yields a strategy at d+2. wins_step permits an
earlier win without further execution. The precondition that White
has not already won is supplied at the empty root and maintained in
wins_force. This translation does not assume that certificates are
well-formed. ForceBlack 81 and 225 are both corollaries. The theorem h8_forces_win
makes the opening explicit: 80 more plies with White to move.

## The input and its cuts

plain.p is a preorder string of literal Black moves. It starts with 112.
For the first White reply use the ordered representatives
112+15r+c, for 1≤r≤7 and 0≤c≤r. Subsequent explicit White replies are
implicit in the byte layout: children in increasing physical index.
In this specific tape no explicit Black move itself ends the game.
The Lean rule is only sufficient and need not accept other winning
strategies, including tapes with an explicit terminal or another order.

The 35 lengths in split.py are an untrusted index. Each
slice is a self-contained sequence (every byte 0–224), with no link,
pass, zone or reference to another state. For inclusion as a Lean String
the generator encodes byte x as Unicode scalar U+0100+x. Decoding is
checked against each slice. pieces.json records per-slice offsets and
digests. The total size is 49,648,963 bytes including the opening byte.
Soundness holds for arbitrary input. The game-value theorem and the
byte-for-byte identity checks serve different purposes: Lean verifies
the strategy, and the manifest identifies the files used to replay it.

The strategy for W127, the largest slice, begins H8 H9 G9. Each W*.lean
proves Solved s, i.e. a win for *any* valid realization of its starting
state. The state is computed by Lean itself from a two-move prefix.
Checks limit byte access, tree fuel and sibling enumeration; a zero
offset rejects. Positive offsets must consume the full slice. A nonzero
return already suffices for logical soundness; no parser uniqueness proof
is needed. The finite H8 reduction in Reps.lean supplies the proof that
the specific starting states are valid.

## Local rule

For each colour a plane k=0,…,4 has bit i set iff the i-th window is
not blocked by the opponent and has at least k stones of that colour.
Placing your stone advances the thresholds through that cell, placing
the opponent's clears affected bits. Geometry, Count, Planes and State
prove these invariants for every indexed window, the exact empty-cell
mask and disjointness. Nonexistent line indices are harmless. Three
thresholds matter after a proposed Black stone:

1. Reject if a live White four exists. Otherwise no next White move
   can complete a five (no_kill and white_safe).
2. If any live Black four exists, intersect its nonempty gap sets
   with those of the other live fours. A White move outside the
   intersection leaves some immediate winning cell. A counter-four
   therefore does not rescue White. Keep every legal move inside.
3. Otherwise, for every pair of live Black threes sharing an empty
   center with distinct other empty tips, intersect the three-cell stop
   sets. Keep all moves in that intersection **plus** every empty cell
   on any unblocked White three. An omitted move misses the center
   and both tips of a particular pair. It cannot win or make a live
   four. Black plays that center; White cannot win in reply and can
   occupy at most one tip. The other completes a Black five. Repeated
   tips are never used as independent threats. Multiple pairs need no
   special convention: the pair whose stop set is missed is enough.

Omitting a Black witness cannot falsely prove a win; failing to enumerate
all White danger lines could, so cover falls back to the whole board on
fuel exhaustion. At an implicit ending based at ply p just after Black
moves, the rules budget p+2 (four) or p+4 (fork), including the decisive
Black move. All explicitly retained responses are visited and must have
valid tactics. The base theorem is omit_sound; visit_sound, step_sound,
run_sound and piece_sound justify traversal. Solver cutoffs do not
appear in hypothesis lists.

## From branches to the board

Mirror transports legal moves, wins for both colours and the full Wins
derivation through a self-inverse map. Grid proves that column reflection
and transpose have this property by coordinate arithmetic for each
direction (permitting a reversed window). Reps composes the reflections,
uses kernel reduction on the 225 possible indices to check coverage,
and reduces all legal first responses to SolvedList firstStates.
Orbits.lean proves the list with tightened clocks. In Victory.lean,
base_list restores the ordinary clocks to close the root.
Only the generated data checks use native_decide in the theorem's
dependency graph. The separate Checks.lean smoke test is not imported.

## Per-reply deadlines

A branch with proposed total bound t is checked at an initial clock
2 + (81 − t) rather than 2. Subtraction here is Nat subtraction.
Only the clock changes. All state invariants, in particular which
moves remain legal, are unchanged (unchanged). This is accounting, not
an addition of dummy stones or passes. The Wins index is a charged ply
count, equal to elapsed plies when no charge is imposed. The proof
earlier weakens a winning deadline by induction over that strategy.
For the ordinary game, base_list strips the charges and supplies the
same firstStates proof as before. For the graded result, charged_reply
preserves the charge under the verified symmetries, then wins_force
gives a victory with k−2 moves left for any k ≥ t, as
(2 + (81 − t)) + (k − 2) ≥ 81. The formula holds even without a
syntactic bound on the proposed t. An artificially small t would
make the corresponding data check harder, never easier.

byPly k filters the physical indices 0,…,224, excludes H8, and checks
bound ≤ k. It has no duplicates by by_ply_legal. The length theorem
rates and the explicit exception list except_cross use decide +kernel.
The separate statements replies_by_ply and outside_cross apply
the inspected data to those indices. The C++ replay reports the
unconditional bound. Optional trace81.py records a maximum for each
root for comparison; the trace plays no role in the Lean proof.
