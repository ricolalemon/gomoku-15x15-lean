import State
namespace G15

def mask : List Nat → Nat
  | [] => 0
  | x :: xs => single x ||| mask xs

theorem mask_spec {l : List Nat} {x : Nat} : (mask l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons hd tl ih => simp [mask,Nat.testBit_or,ih]; rw [eq_comm]

def lineMasks : Array Nat := (windows.map mask).toArray

@[inline] def row (i : Nat) : Nat := lineMasks[i]?.getD 0

theorem row_spec {i x : Nat} :
    (row i).testBit x = true ↔ ∃ l, windows[i]? = some l ∧ x ∈ l := by
  simp only [row, lineMasks, List.getElem?_toArray, List.getElem?_map]
  cases h : windows[i]? <;> simp [mask_spec]

/-- Iterate the set bits in decreasing order. Only used to extract witnesses
    for Black. Dropping a witness here merely leaves more explicit branches. -/
def extract : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, active, space =>
    if active = 0 then [] else
      let j := active.log2
      (row j &&& space) :: extract n (active ^^^ single j) space

theorem bit_remove {s i j : Nat} (h : s.testBit j = true) :
    (s ^^^ single j).testBit i = true ↔ s.testBit i = true ∧ i ≠ j := by
  rw [Nat.testBit_xor,bit_single]
  by_cases he : j = i
  · subst i; simp [h]
  · simp [he,Ne.symm he]

theorem extract_mem {n active space m : Nat} (h : m ∈ extract n active space) :
    ∃ i, active.testBit i = true ∧ m = row i &&& space := by
  induction n generalizing active with
  | zero => simp [extract] at h
  | succ n ih =>
    rw [extract] at h
    split at h
    · contradiction
    · rename_i hn
      have hb := Nat.testBit_log2 hn
      rcases List.mem_cons.mp h with e|t
      · exact ⟨_,hb,e⟩
      · obtain ⟨i,hi,eq⟩ := ih t
        exact ⟨i,((bit_remove hb).mp hi).1,eq⟩

/-- Over-approximate all White counter-building moves. Out of fuel, retain
    every square. -/
def cover : Nat → Nat → Nat
  | 0, _ => whole
  | n+1, active =>
    if active = 0 then 0 else
      let j := active.log2
      row j ||| cover n (active ^^^ single j)

theorem cover_spec {i x a : Nat} {l} (n : Nat) (hl : windows[i]? = some l)
    (ha : a.testBit i = true) (hx : x ∈ l) : (cover n a).testBit x = true := by
  induction n generalizing a with
  | zero =>
    rw [cover,whole,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true ((windows_info (get_mem hl)).2.2 _ hx)
  | succ n ih =>
    have ne : a ≠ 0 := by rintro rfl; simp at ha
    simp only [cover,if_neg ne,Nat.testBit_or,Bool.or_eq_true]
    by_cases hi : i = a.log2
    · exact .inl (row_spec.mpr ⟨l,hi ▸ hl,hx⟩)
    · exact .inr (ih ((bit_remove (Nat.testBit_log2 ne)).mpr ⟨ha,hi⟩))

end G15
