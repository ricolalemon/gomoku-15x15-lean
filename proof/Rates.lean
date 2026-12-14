import Board
namespace G15

/- A stricter upper bound can be checked with the same 81-ply tactic
   by moving only its accounting clock forward. No board bits change. -/
def boundRep : Nat → Nat
  | 127 => 81
  | 128 => 59
  | 142 => 39
  | 143 => 43
  | 144 => 39
  | 157 => 33
  | 158 => 35
  | 159 => 33
  | 160 => 31
  | 172 => 31
  | 173 => 33
  | 174 => 31
  | 175 => 35
  | 176 => 31
  | 187 => 29
  | 188 => 29
  | 189 => 31
  | 190 => 29
  | 191 => 29
  | 192 => 29
  | 202 => 29
  | 203 => 29
  | 204 => 29
  | 205 => 29
  | 206 => 29
  | 207 => 29
  | 208 => 29
  | 217 => 29
  | 218 => 29
  | 219 => 29
  | 220 => 29
  | 221 => 29
  | 222 => 29
  | 223 => 29
  | 224 => 27
  | _ => 81

def bound (y : Nat) : Nat := boundRep (canon y)
def charge (y : Nat) : State :=
  { prefixState [112,y] with ply := 2 + (deadline - boundRep y) }
def charged := reps.map charge

theorem earlier {b w d} (h : Wins d b w) {i : Nat} (e : i ≤ d) : Wins i b w := by
  induction h generalizing i with
  | finish x leg f time => exact .finish x leg f (by omega)
  | move x leg late ex safe next ih =>
    exact .move x leg late ex safe (fun y hy => ih y hy (by omega))

theorem unchanged {s : State} {b w k} (h : Valid s b w) :
    Valid { s with ply := k } b w := ⟨h.bit,h.bGood,h.wGood,h.dis⟩

theorem base_list (h : SolvedList charged) : SolvedList firstStates := by
  intro s m b w valid
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  have t : charge y ∈ charged := List.mem_map.mpr ⟨y,hy,rfl⟩
  have hh := h _ t (unchanged valid)
  exact earlier hh (Nat.le_add_right 2 _)

def Replied (d y : Nat) := Wins d (put empty 112) (put empty y)

theorem bring {f d y} (h : Mirror f) (center : f 112 = 112) (hy : y < 225)
    (r : Replied d (f y)) : Replied d y := by
  have z := wins_view h r
  rw [view_put h (by decide : 112 < 225),view_put h (h.valid hy),
      center,h.inv hy,view_empty] at z
  exact z

theorem right_shift {d y} (h : y < 225) (r : Replied d (rightHalf y)) : Replied d y := by
  unfold rightHalf at r
  split at r
  · exact bring flip_mirror (by decide) h r
  · exact r

theorem ordered_shift {d y} (h : y < 225) (r : Replied d (orderRC y)) : Replied d y := by
  unfold orderRC at r
  split at r
  · exact bring swap_mirror (by decide) h r
  · exact r


theorem bot_shift {d y} (h : y < 225) (r : Replied d (botHalf y)) : Replied d y :=
  bring swap_mirror (by decide) h
    (right_shift (swap_valid h)
      (bring swap_mirror (by decide) (right_valid (swap_valid h)) r))

theorem canon_shift {d y} (h : y < 225) (r : Replied d (canon y)) : Replied d y :=
  right_shift h (bot_shift (right_valid h) (ordered_shift (bot_valid (right_valid h)) r))

theorem sharp_rep (h : SolvedList charged) {y} (hy : y ∈ reps) :
    Replied (2+(deadline-boundRep y)) y := by
  have info := List.all_eq_true.mp reps_legal y hy
  simp at info
  have leg : free (put empty 112) empty y := by
    simp [free,put,empty,info.1,info.2]
  have v := valid_initial.takeBlack (x:=112) (by simp [free,empty])
  have m : charge y ∈ charged := List.mem_map.mpr ⟨y,hy,rfl⟩
  exact h _ m (unchanged (v.takeWhite leg))

theorem charged_reply (h : SolvedList charged) {y} (hy : y < 225) (ne : y ≠ 112)
    {k : Nat} (hk : bound y ≤ k) :
    ForceBlack (k-2) .black (put empty 112) (put empty y) := by
  have r := canon_shift hy (sharp_rep h (rep_mem hy ne))
  have v := valid_initial.takeBlack (x:=112) (by simp [free,empty])
  have leg : free (put empty 112) empty y := by simp [free,put,empty,hy,ne]
  have safe := v.white_safe (by simp [takeB,initial,block,start]) leg
  unfold bound at hk
  exact wins_force r safe _ (by omega)


def nearCross (y : Nat) : Bool := [97,111,113,127].contains y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem except_cross :
    (List.range 225).all (fun y => y == 112 || nearCross y || decide (bound y ≤ 59)) =
      true := by decide +kernel

def byPly (k : Nat) :=
  (List.range 225).filter (fun y => y != 112 && decide (bound y ≤ k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem rates : [29,35,39,43,59,81].map (fun k => (byPly k).length) =
    [136,200,208,216,220,224] := by decide +kernel

theorem by_ply_legal (k : Nat) : (byPly k).Nodup := List.nodup_range.filter _

theorem grouped (h : SolvedList charged) (k : Nat) (y : Nat) (hy : y ∈ byPly k) :
    free (put empty 112) empty y ∧
    ForceBlack (k-2) .black (put empty 112) (put empty y) := by
  simp [byPly] at hy
  obtain ⟨hl,ne,he⟩ := hy
  exact ⟨by simp [free,put,empty,hl,ne], charged_reply h hl ne he⟩

theorem except_cross_win (h : SolvedList charged) {y} (hy : y < 225) (ne : y ≠ 112)
    (nx : nearCross y = false) :
    ForceBlack 57 .black (put empty 112) (put empty y) := by
  have hb := List.all_eq_true.mp except_cross y (List.mem_range.mpr hy)
  simp [ne,nx] at hb
  exact charged_reply h hy ne hb

end G15
