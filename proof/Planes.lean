import Count
namespace G15

/-- One bit per window. Each field uses an "at least" threshold; the
    threshold-zero plane is exactly the lines unblocked by the opponent. -/
structure Planes where
  z : Nat
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  deriving Inhabited

def start : Planes := ⟨allLines, 0, 0, 0, 0⟩

@[inline] def advance (a : Planes) (ms : Nat) : Planes :=
  ⟨a.z, a.one ||| (ms &&& a.z), a.two ||| (ms &&& a.one),
    a.three ||| (ms &&& a.two), a.four ||| (ms &&& a.three)⟩

@[inline] def block (a : Planes) (ms : Nat) : Planes :=
  ⟨a.z &&& ms, a.one &&& ms, a.two &&& ms,
   a.three &&& ms, a.four &&& ms⟩

def Tracks (a b : Cells) (s k : Nat) : Prop :=
  ∀ i l, windows[i]? = some l →
    (s.testBit i = true ↔ clean b l ∧ k ≤ l.countP a)

structure Good (a b : Cells) (p : Planes) : Prop where
  z : Tracks a b p.z 0
  one : Tracks a b p.one 1
  two : Tracks a b p.two 2
  three : Tracks a b p.three 3
  four : Tracks a b p.four 4

variable {a b : Cells} {s t k x : Nat} {p : Planes}

theorem track_inc (lo : Tracks a b s k) (hi : Tracks a b t (k+1))
    (hx : x < 225) (ha : a x = false) :
    Tracks (put a x) b (t ||| (inc x &&& s)) (k+1) := by
  intro i l hl
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
      hi i l hl, lo i l hl, inc_get hl hx, add_count ha (windows_info (get_mem hl)).2.1]
  by_cases h : x ∈ l
  · simp only [h, if_true, true_and]; grind
  · simp [h]

theorem track_block (h : Tracks a b s k) (hx : x < 225) :
    Tracks a (put b x) (s &&& avoid x) k := by
  intro i l hl
  rw [Nat.testBit_and, Bool.and_eq_true, h i l hl, avoid_get hl hx, clean_step]
  exact ⟨fun ⟨⟨hc,hk⟩,hm⟩ => ⟨⟨hc,hm⟩,hk⟩,fun ⟨⟨hc,hm⟩,hk⟩ => ⟨⟨hc,hk⟩,hm⟩⟩

theorem good_advance (h : Good a b p) (hx : x < 225) (ha : a x = false) :
    Good (put a x) b (advance p (inc x)) := by
  refine ⟨?_, track_inc h.z h.one hx ha, track_inc h.one h.two hx ha,
    track_inc h.two h.three hx ha, track_inc h.three h.four hx ha⟩
  intro i l hl
  simp [advance,h.z i l hl]

theorem good_block (h : Good a b p) (hx : x < 225) :
    Good a (put b x) (block p (avoid x)) :=
  ⟨track_block h.z hx,track_block h.one hx,track_block h.two hx,
    track_block h.three hx,track_block h.four hx⟩

theorem good_start : Good empty empty start := by
  constructor <;> intro i l hl <;> simp [start, bit_univ hl, clean, empty_count]
  exact fun _ _ => rfl

end G15
