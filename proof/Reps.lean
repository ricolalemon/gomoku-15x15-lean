import Grid
namespace G15

def reps : List Nat := [127,128,142,143,144,157,158,159,160,172,173,174,175,176,187,188,189,190,191,192,202,203,204,205,206,207,208,217,218,219,220,221,222,223,224]

/-- Normalize the column to the right half, then the row to the bottom
    half via transpose, then put the larger coordinate in the row. -/
def rightHalf (y : Nat) : Nat := if y%15 < 7 then flipC y else y
def botHalf (y : Nat) : Nat := swapRC (rightHalf (swapRC y))
def orderRC (y : Nat) : Nat := if y/15 < y%15 then swapRC y else y
def canon (y : Nat) : Nat := orderRC (botHalf (rightHalf y))

theorem right_valid {y} (h : y < 225) : rightHalf y < 225 := by
  unfold rightHalf
  split
  · exact flip_valid h
  · exact h

theorem right_back {y} (h : y < 225) (r : Answered (rightHalf y)) : Answered y := by
  unfold rightHalf at r
  split at r
  · exact answered_back flip_mirror (by decide) h r
  · exact r

theorem ordered_back {y} (h : y < 225) (r : Answered (orderRC y)) : Answered y := by
  unfold orderRC at r
  split at r
  · exact answered_back swap_mirror (by decide) h r
  · exact r

theorem bot_valid {y} (h : y < 225) : botHalf y < 225 :=
  swap_valid (right_valid (swap_valid h))

theorem bot_back {y} (h : y < 225) (r : Answered (botHalf y)) : Answered y :=
  answered_back swap_mirror (by decide) h
    (right_back (swap_valid h)
      (answered_back swap_mirror (by decide) (right_valid (swap_valid h)) r))

theorem canon_back {y} (h : y < 225) (r : Answered (canon y)) : Answered y :=
  right_back h (bot_back (right_valid h) (ordered_back (bot_valid (right_valid h)) r))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_covered : (List.range 225).all
    (fun y => y == 112 || reps.contains (canon y)) = true := by decide +kernel


theorem rep_mem {y} (h : y < 225) (ne : y ≠ 112) : canon y ∈ reps := by
  have t := List.all_eq_true.mp all_covered y (List.mem_range.mpr h)
  simpa [ne] using t

theorem reps_legal : reps.all (fun y => y < 225 && y != 112) = true := by decide +kernel

def firstStates := reps.map fun y => prefixState [112,y]

theorem answer_rep (h : SolvedList firstStates) {y} (hy : y ∈ reps) : Answered y := by
  have info := List.all_eq_true.mp reps_legal y hy
  simp at info
  have freeY : free (put empty 112) empty y := by
    simp [free,put,empty,info.1,info.2]
  have center := valid_initial.takeBlack (x:=112) (by simp [free,empty])
  have m : prefixState [112,y] ∈ firstStates := List.mem_map.mpr ⟨y,hy,rfl⟩
  exact h _ m (center.takeWhite freeY)

theorem center_solution (proofs : SolvedList firstStates) : FirstCenter := by
  have fc : free empty empty 112 := by simp [free,empty]
  have vc := valid_initial.takeBlack fc
  refine ⟨fc,⟨0,by simp [free,put,empty]⟩,?_⟩
  intro y hy
  have ne : y ≠ 112 := by rintro rfl; simp [free,put] at hy
  exact ⟨vc.white_safe (by simp [takeB,initial,block,start]) hy, canon_back hy.1 (answer_rep proofs (rep_mem hy.1 ne))⟩

theorem from_reps (proofs : SolvedList firstStates) : Wins 0 empty empty :=
  center_wins (center_solution proofs)

end G15
