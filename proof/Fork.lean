import Threat
namespace G15

/-- White moves outside this mask leave a fork with common move x and
    two distinct replies r,t. An unrecognized pattern omits nothing. -/
@[inline] def cut (m n : Nat) : Nat :=
  let common := m &&& n
  if common = 0 ∨ m = n then whole else
    let x := common.log2
    let a := m ^^^ single x
    let b := n ^^^ single x
    if a = 0 ∨ b = 0 ∨ a.log2 = b.log2 then whole else m ||| n

variable {s : State} {b w : Cells} {x y r t m n : Nat}

def Stop (s : State) (b w : Cells) (mask : Nat) : Prop :=
  ∀ y, free b w y → (cover 572 s.white.three).testBit y ≠ true →
     mask.testBit y ≠ true → Wins (s.ply+1) b (put w y)

theorem outside_whole (hy : free b w y) (h : whole.testBit y ≠ true) : False :=
  h (by rw [whole,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hy.1)

theorem stop_all : Stop s b w whole :=
  fun _ hy _ h => (outside_whole hy h).elim

theorem stop_and {m n : Nat} (u : Stop s b w m) (v : Stop s b w n) :
    Stop s b w (m &&& n) := by
  intro y hy h bad
  simp only [ne_eq,Nat.testBit_and,Bool.and_eq_true] at bad
  by_cases e : m.testBit y = true
  · exact v y hy h (fun ne => bad ⟨e,ne⟩)
  · exact u y hy h e

theorem fork_win (late : s.ply+3 < deadline) (hs : Valid s b w) (h4 : s.white.four = 0)
    (hy : free b w y) (nc : (cover 572 s.white.three).testBit y ≠ true)
    (hx : free b w x) (nx : x ≠ y) (nr : r ≠ y) (nt : t ≠ y) (ne : r ≠ t)
    (hr : free (put b x) w r) (ht : free (put b x) w t)
    (wr : Five (put (put b x) r)) (wt : Five (put (put b x) t)) : Wins (s.ply+1) b (put w y) := by
  have f := free_after_w hx nx
  have fr := free_after_w hr nr
  have ft := free_after_w ht nt
  refine wins_step (by omega : s.ply+1 < deadline) f ⟨r,fr⟩ (fun _ hz => white_no_race hs h4 hy nc f hz) ?_
  intro z _
  by_cases e : r = z
  · subst z
    exact win_now (free_after_w ft (Ne.symm ne)) wt late
  · exact win_now (free_after_w fr e) wr late

theorem cut_stop (late : s.ply+3 < deadline) (hs : Valid s b w) (h4 : s.white.four = 0)
    (hm : Threat s b 3 m) (hn : Threat s b 3 n) : Stop s b w (cut m n) := by
  unfold cut
  simp only
  split
  · exact stop_all
  · rename_i h
    have hc := Nat.testBit_log2 (mt Or.inl h)
    generalize (m &&& n).log2 = x at *
    rw [Nat.testBit_and,Bool.and_eq_true] at hc
    split
    · exact stop_all
    · rename_i hh
      have ha := Nat.testBit_log2 (mt Or.inl hh)
      have hb := Nat.testBit_log2 (mt (fun h => Or.inr (Or.inl h)) hh)
      generalize (m ^^^ single x).log2 = r at *
      generalize (n ^^^ single x).log2 = t at *
      obtain ⟨mr,rx⟩ := (bit_remove hc.1).mp ha
      obtain ⟨nt,tx⟩ := (bit_remove hc.2).mp hb
      obtain ⟨hx,hr,wr⟩ := finish_pair hs hm hc.1 mr rx
      obtain ⟨_,ht,wt⟩ := finish_pair hs hn hc.2 nt tx
      intro y hy nc bad
      simp only [ne_eq,Nat.testBit_or,Bool.or_eq_true] at bad
      have nx : x ≠ y := by rintro rfl; exact bad (.inl hc.1)
      have nr : r ≠ y := by rintro rfl; exact bad (.inl mr)
      have nt' : t ≠ y := by rintro rfl; exact bad (.inr nt)
      exact fork_win late hs h4 hy nc hx nx nr nt' (fun e => hh (.inr (.inr e))) hr ht wr wt

end G15
