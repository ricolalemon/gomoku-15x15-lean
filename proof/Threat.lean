import Gaps
namespace G15

/-- Each free cell of a retained active line is a usable witness. -/
def Threat (s : State) (b : Cells) (k m : Nat) : Prop :=
  ∀ x, m.testBit x = true →
    s.space.testBit x = true ∧
    (∃ l ∈ windows, k ≤ l.countP b ∧ ∀ t, m.testBit t = true → t ∈ l)

variable {s : State} {b w : Cells} {x y z i m k a n : Nat}

theorem extract_threat (ht : Tracks b w a k) (hm : m ∈ extract n a s.space) :
    Threat s b k m := by
  obtain ⟨i,hi,rfl⟩ := extract_mem hm
  intro x hx
  rw [Nat.testBit_and,Bool.and_eq_true] at hx
  obtain ⟨l,hl,_⟩ := row_spec.mp hx.1
  refine ⟨hx.2,l,get_mem hl,((ht i l hl).mp hi).2,?_⟩
  intro t h
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨l',hl',ht'⟩ := row_spec.mp h.1
  rw [hl] at hl'
  cases hl'
  exact ht'

/-- Off a four, playing its gap is an immediate finish. -/
theorem finish_gap (hs : Valid s b w) (ht : Threat s b 4 m)
    (hx : m.testBit x = true) : free b w x ∧ Five (put b x) := by
  obtain ⟨e,l,hl,c,t⟩ := ht x hx
  have f := (hs.bit x).mp e
  refine ⟨f,count_five hl ?_⟩
  rw [add_count f.2.1 (windows_info hl).2.1, if_pos (t x hx)]
  omega
/-- After playing one hole of a three, either other distinct free hole fills it. -/
theorem finish_pair (hs : Valid s b w) (ht : Threat s b 3 m)
    (hx : m.testBit x = true) (hz : m.testBit z = true) (nz : z ≠ x) :
    free b w x ∧ free (put b x) w z ∧ Five (put (put b x) z) := by
  obtain ⟨e,l,hl,c,t⟩ := ht x hx
  have f := (hs.bit x).mp e
  have g := free_after_b ((hs.bit z).mp (ht z hz).1) nz
  refine ⟨f,g,count_five hl ?_⟩
  have nd := (windows_info hl).2.1
  rw [add_count g.2.1 nd, add_count f.2.1 nd, if_pos (t x hx), if_pos (t z hz)]
  omega

theorem white_no_race (hs : Valid s b w) (h4 : s.white.four = 0)
    (hy : free b w y) (no : (cover n s.white.three).testBit y ≠ true)
    (hx : free b (put w y) x) (hz : free (put b x) (put w y) z) :
    ¬ Five (put (put w y) z) := by
  apply no_kill (dis_symm ((hs.takeWhite hy).takeBlack hx).dis) _ hz.2.2 hz.2.1
  intro l hl hc
  have hc' := (clean_step.mp hc).1
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hl
  have hj' := List.getElem?_eq_getElem hj
  have h := hs.wGood.four j _ hj'
  simp only [h4,Nat.zero_testBit,Bool.false_eq_true,hc',true_and,false_iff,Nat.not_le] at h
  rw [add_count hy.2.2 (windows_info hl).2.1]
  split
  · rename_i he
    by_cases t : 3 ≤ windows[j].countP w
    · exact absurd (cover_spec n hj' ((hs.wGood.three j _ hj').mpr ⟨hc',t⟩) he) no
    · omega
  · omega

end G15
