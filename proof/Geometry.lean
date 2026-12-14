import Game
namespace G15

/- Maps finite incidence into bitsets. The geometric facts below do not
   depend on enumerating sample games, or on a native oracle. -/
def bits {α} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (bits p xs <<< 1) ||| (p x).toNat

theorem bits_spec {α} (p : α → Bool) (l : List α) (i : Nat) :
    (bits p l).testBit i = true ↔ ∃ x, l[i]? = some x ∧ p x = true := by
  induction l generalizing i with
  | nil => simp [bits]
  | cons hd tl ih =>
    cases i with
    | zero => cases h : p hd <;> simp [bits, h]
    | succ j =>
      simp [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat, ih]

def whole : Nat := 2^225 - 1
def allLines : Nat := 2^windows.length - 1
def table : Array Nat :=
  ((List.range 225).map fun x => bits (fun l : List Nat => l.contains x) windows).toArray

@[inline] def inc (x : Nat) : Nat := table[x]?.getD 0
@[inline] def avoid (x : Nat) : Nat := allLines ^^^ inc x
@[inline] def single (x : Nat) : Nat := 1 <<< x
@[inline] def erase (s x : Nat) : Nat := s ^^^ (s &&& single x)

theorem single_pow (x : Nat) : single x = 2^x := by simp [single, Nat.shiftLeft_eq]
@[simp] theorem bit_single {x i : Nat} : (single x).testBit i = decide (x = i) := by
  rw [single_pow, Nat.testBit_two_pow]

@[simp] theorem bit_erase {s x i : Nat} :
    (erase s x).testBit i = true ↔ s.testBit i = true ∧ i ≠ x := by
  simp only [erase, Nat.testBit_xor, Nat.testBit_and, bit_single]
  by_cases h : x = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem inc_spec {x i : Nat} (hx : x < 225) :
    (inc x).testBit i = true ↔ ∃ l, windows[i]? = some l ∧ x ∈ l := by
  simp [inc, table, bits_spec, hx]


theorem windows_info {l} (hl : l ∈ windows) :
    l.length = 5 ∧ l.Nodup ∧ ∀ x ∈ l, x < 225 := by
  unfold windows at hl
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hl
  obtain ⟨x,hx,d,hd,hh⟩ := hl
  split at hh
  · rename_i h
    have hd' : 0 < d := by simp at hd; omega
    cases hh
    simp
    omega
  · contradiction

theorem get_mem {i : Nat} {l} (h : windows[i]? = some l) :
    l ∈ windows := List.mem_of_getElem? h

theorem inc_get {x i : Nat} {l}
    (hl : windows[i]? = some l) (hx : x < 225) :
    (inc x).testBit i = true ↔ x ∈ l := by rw [inc_spec hx]; simp [hl]

theorem bit_univ {i : Nat} {l} (hl : windows[i]? = some l) :
    allLines.testBit i = true := by
  simp [allLines, Nat.testBit_two_pow_sub_one, List.getElem?_eq_some_iff.mp hl |>.choose]

theorem avoid_get {x i : Nat} {l}
    (hl : windows[i]? = some l) (hx : x < 225) :
    (avoid x).testBit i = true ↔ x ∉ l := by
  simp [avoid, Nat.testBit_xor, bit_univ hl, ← inc_get hl hx]

end G15
