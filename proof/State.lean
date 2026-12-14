import Planes
namespace G15

structure State where
  ply : Nat
  space : Nat
  black : Planes
  white : Planes
  deriving Inhabited

def initial : State := ⟨0, whole, start, start⟩

@[inline] def takeB (s : State) (x : Nat) : State :=
  let ms := inc x
  ⟨s.ply+1, s.space ^^^ single x, advance s.black ms, block s.white (allLines ^^^ ms)⟩

@[inline] def takeW (s : State) (x : Nat) : State :=
  let ms := inc x
  ⟨s.ply+1, s.space ^^^ single x, block s.black (allLines ^^^ ms), advance s.white ms⟩

structure Valid (s : State) (b w : Cells) : Prop where
  bit : ∀ x, s.space.testBit x = true ↔ free b w x
  bGood : Good b w s.black
  wGood : Good w b s.white
  dis : disjoint b w

variable {s : State} {b w : Cells} {x y i : Nat}

theorem valid_initial : Valid initial empty empty := by
  refine ⟨?_,good_start,good_start,fun _ _ => rfl⟩
  intro x
  simp only [initial, whole, Nat.testBit_two_pow_sub_one]
  simp [free, empty]

theorem Valid.takeBlack (h : Valid s b w) (hx : free b w x) : Valid (takeB s x) (put b x) w := by
  refine ⟨?_,good_advance h.bGood hx.1 hx.2.1,good_block h.wGood hx.1,dis_put h.dis hx.2.2⟩
  intro y
  change (s.space ^^^ single x).testBit y = true ↔ _
  rw [Nat.testBit_xor, bit_single]
  by_cases e : x = y
  · subst y; simp [(h.bit x).mpr hx, free, put]
  · simp [e, Ne.symm e, h.bit y, free, put]

theorem Valid.takeWhite (h : Valid s b w) (hx : free b w x) : Valid (takeW s x) b (put w x) := by
  refine ⟨?_,good_block h.bGood hx.1,good_advance h.wGood hx.1 hx.2.2,
    dis_symm (dis_put (dis_symm h.dis) hx.2.1)⟩
  intro y
  change (s.space ^^^ single x).testBit y = true ↔ _
  rw [Nat.testBit_xor, bit_single]
  by_cases e : x = y
  · subst y; simp [(h.bit x).mpr hx, free, put]
  · simp [e, Ne.symm e, h.bit y, free, put]

theorem Valid.white_safe (h : Valid s b w) (h4 : s.white.four = 0)
    (hy : free b w y) : ¬ Five (put w y) := by
  apply no_kill (dis_symm h.dis) _ hy.2.2 hy.2.1
  intro l hl hc
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
  have t := h.wGood.four i _ (List.getElem?_eq_getElem hi)
  simp [h4, hc] at t
  exact t

theorem Valid.reply (h : Valid s b w) (h_ : s.space ≠ 0) : ∃ y, free b w y :=
  ⟨s.space.log2, (h.bit _).mp (Nat.testBit_log2 h_)⟩

end G15
