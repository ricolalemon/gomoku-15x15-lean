import Required
namespace G15

/-- Return 0 on rejection and the next (positive) byte offset on success.
    Children are serialized in increasing order of White's cell number. -/
abbrev Runner := State → Nat → Nat

@[inline] def pick (a : Nat) : Nat := (a ^^^ (a &&& (a - 1))).log2

def visit (go : Runner) (s : State) : Nat → Nat → Nat → Nat
  | 0, pending, pos => if pending = 0 then pos else 0
  | fuel+1, pending, pos =>
    if pending = 0 then pos else
      let y := pick pending
      if !pending.testBit y then 0 else
        let t := go (takeW s y) pos
        if t = 0 then 0 else visit go s fuel (pending ^^^ single y) t

@[inline] def step (go : Runner) (s : State) (x pos : Nat) : Nat :=
  if x ≥ 225 || !s.space.testBit x then 0 else
    let t := takeB s x
    if t.white.four != 0 || t.space == 0 then 0
    else if t.ply + 1 ≥ deadline || (t.black.four == 0 && t.ply + 3 ≥ deadline) then 0
    else visit go t 225 (required t) pos

def run (tape : ByteArray) : Nat → State → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, s, i =>
    if h : i < tape.size then step (run tape fuel) s tape[i].toNat (i+1)
    else 0

def Correct (go : Runner) : Prop :=
  ∀ {s b w i}, Valid s b w → go s i ≠ 0 → Wins s.ply b w

variable {go : Runner} {s : State} {b w : Cells} {i j p n x y : Nat}

theorem visit_sound (corr : Correct go) (hs : Valid s b w)
    (ok : visit go s n p i ≠ 0) (hy : free b w y)
    (mem : p.testBit y = true) : Wins (s.ply+1) b (put w y) := by
  induction n generalizing p i with
  | zero =>
    rw [visit] at ok
    split at ok <;> simp_all
  | succ n ih =>
    rw [visit] at ok
    simp only at ok
    split at ok
    · rename_i e
      simp [e] at mem
    · split at ok
      · contradiction
      · rename_i h
        simp only [Bool.not_eq_true',Bool.not_eq_false] at h
        split at ok
        · contradiction
        · rename_i ht
          by_cases e : y = pick p
          · subst y
            exact corr (hs.takeWhite hy) ht
          · exact ih ok ((bit_remove h).mpr ⟨mem,e⟩)

theorem step_sound (corr : Correct go) (hs : Valid s b w)
    (ok : step go s x i ≠ 0) : Wins s.ply b w := by
  unfold step at ok
  simp only at ok
  split at ok
  · contradiction
  · rename_i h
    simp at h
    have hx := (hs.bit x).mp h.2
    have vt := hs.takeBlack hx
    split at ok
    · contradiction
    · rename_i h'
      simp at h'
      split at ok
      · contradiction
      rename_i he
      simp at he
      have late : enough (takeB s x) := he
      have ht := late.1
      change s.ply+1+1 < deadline at ht
      refine wins_step (by omega : s.ply < deadline) hx (vt.reply h'.2) (fun _ hy => vt.white_safe h'.1 hy) ?_
      intro y hy
      by_cases mem : (required (takeB s x)).testBit y = true
      · exact visit_sound corr vt ok hy mem
      · exact omit_sound late vt h'.1 hy mem

theorem run_sound (tape : ByteArray) (fuel : Nat) : Correct (run tape fuel) := by
  induction fuel with
  | zero => intro s b w i hs h; simp [run] at h
  | succ n ih =>
    intro s b w i hs h
    rw [run] at h
    split at h
    · exact step_sound ih hs h
    · contradiction

end G15
