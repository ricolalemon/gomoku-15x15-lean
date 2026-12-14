import Fork
namespace G15

/-- Intersect the stop masks for every pair. More than two tips at
    a common center are handled automatically by the intersection. -/
def withOne (m : Nat) : List Nat → Nat
  | [] => whole
  | n :: ns => cut m n &&& withOne m ns

def cuts : List Nat → Nat
  | [] => whole
  | m :: ms => withOne m ms &&& cuts ms

def forces : List Nat → Nat
  | [] => whole
  | m :: ms => if m = 0 then forces ms else m &&& forces ms

/-- All non-implicit replies. If a four is present, an immediate win
    takes priority over a non-immediate counter. -/
def required (s : State) : Nat :=
  if s.black.four ≠ 0 then
    s.space &&& forces (extract 572 s.black.four s.space)
  else
    let stops := cuts (extract 572 s.black.three s.space)
    s.space &&& (stops ||| cover 572 s.white.three)

variable {s : State} {b w : Cells} {m y : Nat} {ms : List Nat}

theorem withOne_stop (late : s.ply+3 < deadline) (hs : Valid s b w) (h4 : s.white.four = 0)
    (hm : Threat s b 3 m) (hl : ∀ n ∈ ms, Threat s b 3 n) :
    Stop s b w (withOne m ms) := by
  induction ms with
  | nil => exact stop_all
  | cons n ns ih =>
    exact stop_and (cut_stop late hs h4 hm (hl n (.head _)))
      (ih (fun t h => hl t (.tail _ h)))

theorem cuts_stop (late : s.ply+3 < deadline) (hs : Valid s b w) (h4 : s.white.four = 0)
    (hl : ∀ m ∈ ms, Threat s b 3 m) : Stop s b w (cuts ms) := by
  induction ms with
  | nil => exact stop_all
  | cons m ns ih =>
    have d : ∀ n ∈ ns, Threat s b 3 n := fun t h => hl t (.tail _ h)
    exact stop_and (withOne_stop late hs h4 (hl m (.head _)) d) (ih d)

theorem forces_win (late : s.ply+1 < deadline) (hs : Valid s b w) (hy : free b w y)
    (hl : ∀ m ∈ ms, Threat s b 4 m) (bad : (forces ms).testBit y ≠ true) :
    Wins (s.ply+1) b (put w y) := by
  induction ms with
  | nil => exact (outside_whole hy bad).elim
  | cons m ns ih =>
    have d : ∀ n ∈ ns, Threat s b 4 n := fun t h => hl t (.tail _ h)
    rw [forces] at bad
    split at bad
    · exact ih d bad
    · rename_i ne
      simp only [ne_eq,Nat.testBit_and,Bool.and_eq_true] at bad
      by_cases h : m.testBit y = true
      · exact ih d (fun t => bad ⟨h,t⟩)
      · have hw := Nat.testBit_log2 ne
        obtain ⟨f,hf⟩ := finish_gap hs (hl m (.head _)) hw
        exact win_now (free_after_w f (by rintro rfl; contradiction)) hf late

def enough (s : State) : Prop := s.ply+1 < deadline ∧ (s.black.four = 0 → s.ply+3 < deadline)

theorem omit_sound (late : enough s) (hs : Valid s b w) (h4 : s.white.four = 0)
    (hy : free b w y) (bad : (required s).testBit y ≠ true) : Wins (s.ply+1) b (put w y) := by
  rw [required] at bad
  split at bad
  · simp only [ne_eq,Nat.testBit_and,Bool.and_eq_true,(hs.bit y).mpr hy,true_and] at bad
    exact forces_win late.1 hs hy (fun _ ht => extract_threat hs.bGood.four ht) bad
  · simp only [ne_eq,Nat.testBit_and,Bool.and_eq_true,(hs.bit y).mpr hy,true_and,
      Nat.testBit_or,Bool.or_eq_true] at bad
    rename_i hc
    exact cuts_stop (late.2 (by simpa using hc)) hs h4 (fun _ ht => extract_threat hs.bGood.three ht)
      y hy (mt Or.inr bad) (mt Or.inl bad)

end G15
