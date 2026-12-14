import Geometry

namespace G15

theorem add_count {b : Cells} {x : Nat} (hx : b x = false) {l : List Nat}
    (nd : l.Nodup) :
    l.countP (put b x) = l.countP b + (if x ∈ l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons, List.countP_cons, ih ht]
    by_cases h : y = x
    · subst y
      simp [put, hx, hn]
    · have h' : put b x y = b y := by simp [put, h]
      simp only [List.mem_cons, Ne.symm h, false_or, h']
      omega

def clean (a : Cells) (l : List Nat) : Prop := ∀ t ∈ l, a t = false

theorem clean_step {a : Cells} {x : Nat} {l : List Nat} :
    clean (put a x) l ↔ clean a l ∧ x ∉ l := by
  constructor
  · intro h
    exact ⟨fun t ht => (Bool.or_eq_false_iff.mp (h t ht)).2, fun hx => by
      simpa [put] using h x hx⟩
  · rintro ⟨h,hn⟩ t ht
    have ne : t ≠ x := by rintro rfl; contradiction
    simp [put, ne, h t ht]

theorem empty_count (l : List Nat) : l.countP empty = 0 := by
  apply List.countP_eq_zero.mpr
  simp [empty]

def disjoint (a b : Cells) : Prop := ∀ x, a x = true → b x = false

theorem dis_symm {a b : Cells} (h : disjoint a b) : disjoint b a := by
  intro x hx
  cases ha : a x
  · rfl
  · simp [h x ha] at hx

theorem dis_put {a b : Cells} (h : disjoint a b) {x : Nat} (hx : b x = false) :
    disjoint (put a x) b := by
  intro t ht
  by_cases e : t = x
  · exact e ▸ hx
  · exact h t (by simpa [put,e] using ht)

theorem count_five {l : List Nat} {a : Cells} (hl : l ∈ windows)
    (h : 5 ≤ l.countP a) : Five a := by
  obtain ⟨len,_,_⟩ := windows_info hl
  have hle := List.countP_le_length (l := l) (p := a)
  exact ⟨l,hl,List.countP_eq_length.mp (by omega)⟩

theorem no_kill {a b : Cells} (hd : disjoint a b)
    (safe : ∀ l ∈ windows, clean b l → l.countP a < 4)
    {y : Nat} (hay : a y = false) (hby : b y = false) :
    ¬ Five (put a y) := by
  rintro ⟨l,hl,own⟩
  obtain ⟨len,nd,_⟩ := windows_info hl
  have h := safe l hl (fun t ht => dis_put hd hby t (own t ht))
  have c := List.countP_eq_length.mpr own
  rw [add_count hay nd] at c
  split at c <;> omega

end G15
