import Orbits
import Rates
namespace G15
set_option maxRecDepth 8192 in
theorem graded : SolvedList charged := covered_proof
theorem certificates : SolvedList firstStates := base_list graded

theorem h8_wins : FirstCenter := center_solution certificates
theorem h8_forces_win : ForceBlack 80 .white (put empty 112) empty :=
  after_center h8_wins
theorem strategy : Wins 0 empty empty := center_wins h8_wins
theorem black_wins_in_81 : ForceBlack 81 .black empty empty := within81 strategy
theorem black_wins : ForceBlack 225 .black empty empty := ordinary_win strategy

open Board in
theorem board_win : Force 81 .black blank blank := lift_empty 81 black_wins_in_81
open Board in
theorem board_h8 : Force 80 .white (add blank 7 7) blank := lift_h8 h8_forces_win

theorem replies_by_ply (k y : Nat) (hy : y ∈ byPly k) :
    free (put empty 112) empty y ∧
    ForceBlack (k-2) .black (put empty 112) (put empty y) :=
  grouped graded k y hy

theorem outside_cross {y : Nat} (hy : y < 225) (ne : y ≠ 112)
    (nx : nearCross y = false) :
    ForceBlack 57 .black (put empty 112) (put empty y) :=
  except_cross_win graded hy ne nx

#print axioms G15.Board.force_iff
#print axioms G15.base_list
#print axioms G15.charged_reply
#print axioms G15.run_sound
#print axioms G15.piece_sound
#print axioms G15.from_reps
#print axioms G15.ordinary_win
#print axioms G15.within81
#print axioms G15.after_center
#print axioms G15.h8_forces_win
#print axioms G15.black_wins_in_81
#print axioms G15.black_wins
#print axioms G15.board_win
#print axioms G15.board_h8
#print axioms G15.replies_by_ply
#print axioms G15.outside_cross
end G15
