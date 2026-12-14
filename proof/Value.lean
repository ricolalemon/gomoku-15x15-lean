import Reps
namespace G15

/- A conventional bounded game predicate, independent of the verification
   procedure. A state is inspected *before* the next move; draw and White win
   are both false here. Coord-free index x corresponds to (x/15,x%15). -/
inductive Side where | black | white

def ForceBlack : Nat → Side → Cells → Cells → Prop
  | 0, _, b, w => Five b ∧ ¬ Five w
  | n+1, turn, b, w =>
    ¬ Five w ∧ (Five b ∨ match turn with
      | .black => ∃ x, free b w x ∧ ForceBlack n .white (put b x) w
      | .white => (∃ y, free b w y) ∧
          ∀ y, free b w y → ForceBlack n .black b (put w y))

def occupied (b w : Cells) (x : Nat) := b x || w x
def used (b w : Cells) := (List.range 225).countP (occupied b w)

theorem used_lt {b w x} (h : free b w x) : used b w < 225 := by
  have l := List.countP_le_length (p := occupied b w) (l := List.range 225)
  rw [List.length_range] at l
  unfold used
  apply Nat.lt_of_le_of_ne l
  intro e
  have g := (List.countP_eq_length (l := List.range 225) (p := occupied b w)).mp
    (by simpa using e) x (List.mem_range.mpr h.1)
  simp [occupied,h.2.1,h.2.2] at g

theorem used_more {b w x} (h : free b w x) :
    used (put b x) w = used b w + 1 ∧ used b (put w x) = used b w + 1 := by
  have e1 : occupied (put b x) w = put (occupied b w) x := by
    funext z; simp [occupied,put,Bool.or_assoc]
  have e2 : occupied b (put w x) = put (occupied b w) x := by
    funext z; simp [occupied,put,Bool.or_left_comm]
  have hz : occupied b w x = false := by simp [occupied,h.2.1,h.2.2]
  unfold used
  rw [e1,e2,add_count hz List.nodup_range,if_pos (List.mem_range.mpr h.1)]
  exact ⟨rfl,rfl⟩

theorem won_end {b w} (nb : Five b) (nw : ¬ Five w) (n : Nat) (t : Side) :
    ForceBlack n t b w := by
  cases n
  · exact ⟨nb,nw⟩
  · exact ⟨nw,.inl nb⟩

theorem within {d b w} (h : Wins d b w) : d < deadline := by
  induction h with
  | finish _ _ _ t => exact t
  | move _ _ _ ex _ _ ih =>
    obtain ⟨y,hy⟩ := ex
    have := ih y hy
    omega

theorem wins_force {d b w} (h : Wins d b w) (nw : ¬ Five w)
    (n : Nat) (left : deadline ≤ d + n) : ForceBlack n .black b w := by
  induction h generalizing n with
  | @finish d b w x hx hf time =>
    cases n with
    | zero => omega
    | succ m =>
      rw [ForceBlack]
      exact ⟨nw,.inr ⟨x,hx,won_end hf nw m .white⟩⟩
  | @move d b w x hx _ ex safe next ih =>
    obtain ⟨y,hy⟩ := ex
    have lt := within (next y hy)
    cases n with
    | zero => omega
    | succ m =>
      rw [ForceBlack]
      refine ⟨nw,.inr ⟨x,hx,?_⟩⟩
      cases m with
      | zero => omega
      | succ k =>
        rw [ForceBlack]
        refine ⟨nw,.inr ⟨⟨y,hy⟩,?_⟩⟩
        intro z hz
        exact ih z hz (safe z hz) k (by omega)

theorem no_empty_five : ¬ Five empty := by
  rintro ⟨l,hl,h⟩
  have e := List.countP_eq_length.mpr h
  rw [empty_count,(windows_info hl).1] at e
  contradiction

theorem ordinary_win (h : Wins 0 empty empty) : ForceBlack 225 .black empty empty :=
  wins_force h no_empty_five 225 (by decide)

theorem within81 (h : Wins 0 empty empty) : ForceBlack 81 .black empty empty :=
  wins_force h no_empty_five 81 (by decide)

/-- The opening is fixed to H8, before any existential Black move remains. -/
theorem after_center (h : FirstCenter) :
    ForceBlack 80 .white (put empty 112) empty := by
  rw [ForceBlack]
  refine ⟨no_empty_five,.inr ⟨h.2.1,?_⟩⟩
  intro y hy
  have v := h.2.2 y hy
  exact wins_force v.2 v.1 79 (by decide)

end G15
