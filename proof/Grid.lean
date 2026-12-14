import Mirror
namespace G15

def line (p d : Nat) : List Nat := [p,p+d,p+2*d,p+3*d,p+4*d]

def allowed (p d : Nat) : Prop :=
  p + 4*d < 225 ∧ (d = 15 ∨ (d = 14 ∧ p%15 ≥ 4) ∨ (d ≠ 14 ∧ p%15 < 11))

theorem window_spec {l : List Nat} :
    l ∈ windows ↔ ∃ p d, (d = 1 ∨ d = 14 ∨ d = 15 ∨ d = 16) ∧ allowed p d ∧ line p d = l := by
  simp only [windows,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  constructor
  · rintro ⟨p,_,d,hd,h⟩
    split at h
    · rename_i a
      exact ⟨p,d,by simpa using hd,a,Option.some.inj h⟩
    · contradiction
  · rintro ⟨p,d,hd,a,rfl⟩
    have hp : p < 225 := by have := a.1; omega
    refine ⟨p,hp,d,by simpa using hd,?_⟩
    unfold allowed at a
    rw [if_pos a]; rfl

def flipC (x : Nat) : Nat := x/15*15+(14-x%15)
def swapRC (x : Nat) : Nat := x%15*15+x/15

theorem flip_valid {x} (h : x < 225) : flipC x < 225 := by unfold flipC; omega
theorem flip_twice {x : Nat} : flipC (flipC x) = x := by unfold flipC; omega
theorem swap_valid {x} (h : x < 225) : swapRC x < 225 := by unfold swapRC; omega
theorem swap_twice {x} (h : x < 225) : swapRC (swapRC x) = x := by unfold swapRC; omega


theorem flip_mirror : Mirror flipC := by
  refine ⟨fun h => flip_valid h,fun _ => flip_twice,?_⟩
  intro l hl
  obtain ⟨p,d,hd,h,rfl⟩ := window_spec.mp hl
  rcases hd with rfl|rfl|rfl|rfl
  · right; apply window_spec.mpr
    refine ⟨flipC (p+4),1,by decide,?_,?_⟩ <;>
      simp [line,allowed,flipC] at * <;> omega
  · left; apply window_spec.mpr
    refine ⟨flipC p,16,by decide,?_,?_⟩ <;>
      simp [line,allowed,flipC] at * <;> omega
  · left; apply window_spec.mpr
    refine ⟨flipC p,15,by decide,?_,?_⟩ <;>
      simp [line,allowed,flipC] at * <;> omega
  · left; apply window_spec.mpr
    refine ⟨flipC p,14,by decide,?_,?_⟩ <;>
      simp [line,allowed,flipC] at * <;> omega

theorem swap_mirror : Mirror swapRC := by
  refine ⟨fun h => swap_valid h,fun h => swap_twice h,?_⟩
  intro l hl
  obtain ⟨p,d,hd,h,rfl⟩ := window_spec.mp hl
  rcases hd with rfl|rfl|rfl|rfl
  · left; apply window_spec.mpr
    refine ⟨swapRC p,15,by decide,?_,?_⟩ <;>
      simp [line,allowed,swapRC] at * <;> omega
  · right; apply window_spec.mpr
    refine ⟨swapRC (p+56),14,by decide,?_,?_⟩ <;>
      simp [line,allowed,swapRC] at * <;> omega
  · left; apply window_spec.mpr
    refine ⟨swapRC p,1,by decide,?_,?_⟩ <;>
      simp [line,allowed,swapRC] at * <;> omega
  · left; apply window_spec.mpr
    refine ⟨swapRC p,16,by decide,?_,?_⟩ <;>
      simp [line,allowed,swapRC] at * <;> omega

end G15
