import Piece
namespace G15

/-- One self-inverse board symmetry which sends windows to windows.
    Values on non-board indices do not enter into the tactic. -/
structure Mirror (f : Nat → Nat) : Prop where
  valid : ∀ {x}, x < 225 → f x < 225
  inv : ∀ {x}, x < 225 → f (f x) = x
  image : ∀ {l}, l ∈ windows → l.map f ∈ windows ∨ (l.map f).reverse ∈ windows

/-- Clipping means even the ambient infinite function has a canonical value
    away from the 225 cells. -/
def view (f : Nat → Nat) (a : Cells) : Cells :=
  fun t => if t < 225 then a (f t) else false

variable {b w : Cells} {x y : Nat} {f : Nat → Nat}

theorem view_empty : view f empty = empty := by funext t; simp [view,empty]
theorem view_put (h : Mirror f) (hx : x < 225) :
    view f (put b x) = put (view f b) (f x) := by
  funext t
  by_cases ht : t < 225
  · have e : (f t = x) ↔ (t = f x) :=
      ⟨fun u => by rw [← u,h.inv ht], fun u => by rw [u,h.inv hx]⟩
    have g : (f t == x) = (t == f x) := by exact Bool.eq_iff_iff.mpr (by simpa)
    simp [view,put,ht,g]
  · have e : t ≠ f x := by have := h.valid hx; omega
    simp [view,put,ht,e]

theorem free_view (h : Mirror f) (hx : free b w x) :
    free (view f b) (view f w) (f x) :=
  ⟨h.valid hx.1,by simp [view,h.valid hx.1,h.inv hx.1,hx.2.1],
    by simp [view,h.valid hx.1,h.inv hx.1,hx.2.2]⟩

theorem free_back (h : Mirror f) (hx : free (view f b) (view f w) x) :
    free b w (f x) :=
  ⟨h.valid hx.1,by simpa [view,hx.1] using hx.2.1,
    by simpa [view,hx.1] using hx.2.2⟩

theorem five_view (h : Mirror f) : Five (view f b) ↔ Five b := by
  constructor
  · rintro ⟨l,hl,hf⟩
    have a : ∀ x ∈ l.map f, b x = true := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      simpa [view,(windows_info hl).2.2 t ht] using hf t ht
    rcases h.image hl with u|v
    · exact ⟨_,u,a⟩
    · exact ⟨_,v,fun _ ht => a _ (List.mem_reverse.mp ht)⟩
  · rintro ⟨l,hl,hf⟩
    have a : ∀ x ∈ l.map f, view f b x = true := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      have e := (windows_info hl).2.2 t ht
      simp [view,h.valid e,h.inv e,hf t ht]
    rcases h.image hl with u|v
    · exact ⟨_,u,a⟩
    · exact ⟨_,v,fun _ ht => a _ (List.mem_reverse.mp ht)⟩


theorem wins_view {d : Nat} (h : Mirror f) (hw : Wins d b w) :
    Wins d (view f b) (view f w) := by
  induction hw with
  | @finish d b w x hleg hf time =>
    refine Wins.finish (f x) (free_view h hleg) ?_ time
    rw [← view_put h hleg.1,five_view h]
    exact hf
  | @move d b w x hleg _ ex safe _ ih =>
    apply Wins.move (f x) (free_view h hleg)
    · rw [← view_put h hleg.1,five_view h]; assumption
    · obtain ⟨y,hy⟩ := ex
      rw [← view_put h hleg.1]
      exact ⟨_,free_view h hy⟩
    · intro z hz
      rw [← view_put h hleg.1] at hz
      have a := safe _ (free_back h hz)
      have c := mt (five_view (b:=put w (f z)) h).mp a
      rw [view_put h (h.valid hz.1),h.inv hz.1] at c
      exact c
    · intro z hz
      rw [← view_put h hleg.1] at hz ⊢
      have c := ih _ (free_back h hz)
      rw [view_put h (h.valid hz.1),h.inv hz.1] at c
      exact c

def Answered (y : Nat) : Prop := Wins 2 (put empty 112) (put empty y)

theorem answered_back (h : Mirror f) (center : f 112 = 112) (hy : y < 225)
    (r : Answered (f y)) : Answered y := by
  have d := wins_view h r
  rw [view_put h (by decide : 112 < 225),view_put h (h.valid hy),
      center,h.inv hy,view_empty] at d
  exact d

end G15
