import Value

/-! A second statement of the result with two independent coordinates.
    Board, FiveOn and Force use no step numbers, D4 or window table. -/
namespace G15.Board

abbrev Grid := Nat → Nat → Bool
def blank : Grid := fun _ _ => false
def add (a : Grid) (r c : Nat) : Grid :=
  fun u v => (u == r && v == c) || a u v

def legal (b w : Grid) (r c : Nat) : Prop :=
  r < 15 ∧ c < 15 ∧ b r c = false ∧ w r c = false

/-- Right, down, down-right, down-left. The length is *at least* five. -/
def FiveOn (a : Grid) : Prop :=
  (∃ r c, r < 15 ∧ c+4 < 15 ∧ ∀ i : Nat, i < 5 → a r (c+i) = true) ∨
  (∃ r c, r+4 < 15 ∧ c < 15 ∧ ∀ i : Nat, i < 5 → a (r+i) c = true) ∨
  (∃ r c, r+4 < 15 ∧ c+4 < 15 ∧ ∀ i : Nat, i < 5 → a (r+i) (c+i) = true) ∨
  (∃ r c, r+4 < 15 ∧ c < 15 ∧ 4 ≤ c ∧ ∀ i : Nat, i < 5 → a (r+i) (c-i) = true)

def Force : Nat → Side → Grid → Grid → Prop
  | 0, _, b, w => FiveOn b ∧ ¬ FiveOn w
  | n+1, s, b, w =>
      ¬ FiveOn w ∧ (FiveOn b ∨ match s with
        | .black => ∃ r c, legal b w r c ∧ Force n .white (add b r c) w
        | .white => (∃ r c, legal b w r c) ∧
            ∀ r c, legal b w r c → Force n .black b (add w r c))

def read (a : Cells) : Grid :=
  fun r c => decide (r < 15 ∧ c < 15) && a (15*r+c)

theorem read_cell (a : Cells) {r c : Nat} (hr : r < 15) (hc : c < 15) :
    read a r c = a (15*r+c) := by simp [read,hr,hc]

theorem read_blank : read empty = blank := by funext r c; simp [read,empty,blank]

theorem read_add (a : Cells) {r c : Nat} (hr : r < 15) (hc : c < 15) :
    read (put a (15*r+c)) = add (read a) r c := by
  funext u v
  by_cases h : u = r ∧ v = c
  · obtain ⟨rfl,rfl⟩ := h
    simp [read,put,add,hr,hc]
  by_cases hv : v < 15
  · have ne : 15*u+v ≠ 15*r+c := by omega
    have g : ((u == r) && (v == c)) = false := by
      rw [Bool.eq_false_iff]
      simpa using h
    have q : (15*u+v == 15*r+c) = false := by simpa only [beq_eq_false_iff_ne] using ne
    simp only [read,put,add,g,q,Bool.false_or]
  · have ne : v ≠ c := by omega
    simp [read,put,add,hv,ne]

theorem valid_coord {b w : Cells} {r c : Nat} :
    legal (read b) (read w) r c ↔ r < 15 ∧ c < 15 ∧ free b w (15*r+c) := by
  unfold legal free
  by_cases hr : r < 15
  · by_cases hc : c < 15
    · have lt : 15*r+c < 225 := by omega
      simp [read,hr,hc,lt]
    · simp [hc]
  · simp [hr]

theorem has_five (a : Cells) :
    Five a ↔ ∃ p d, (d = 1 ∨ d = 14 ∨ d = 15 ∨ d = 16) ∧ allowed p d ∧
      ∀ i : Nat, i < 5 → a (p+i*d) = true := by
  constructor
  · rintro ⟨l,m,h⟩
    obtain ⟨p,d,hd,hp,rfl⟩ := window_spec.mp m
    refine ⟨p,d,hd,hp,?_⟩
    intro i hi
    apply h
    have t : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases t with rfl|rfl|rfl|rfl|rfl <;> simp [line]
  · rintro ⟨p,d,hd,hp,h⟩
    refine ⟨_,window_spec.mpr ⟨p,d,hd,hp,rfl⟩,?_⟩
    intro x hx
    simp [line] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · simpa using h 0 (by decide)
    · simpa using h 1 (by decide)
    · exact h 2 (by decide)
    · exact h 3 (by decide)
    · exact h 4 (by decide)


theorem five_iff (a : Cells) : Five a ↔ FiveOn (read a) := by
  rw [has_five]
  constructor
  · rintro ⟨p,d,hd,hp,h⟩
    unfold allowed at hp
    rcases hd with rfl|rfl|rfl|rfl
    · refine .inl ⟨p/15,p%15,by omega,by omega,?_⟩
      intro i hi
      rw [read_cell _ (by omega) (by omega)]
      refine Eq.trans (congrArg a ?_) (h i hi)
      omega
    · refine .inr (.inr (.inr ⟨p/15,p%15,by omega,by omega,by omega,?_⟩))
      intro i hi
      rw [read_cell _ (by omega) (by omega)]
      refine Eq.trans (congrArg a ?_) (h i hi)
      omega
    · refine .inr (.inl ⟨p/15,p%15,by omega,by omega,?_⟩)
      intro i hi
      rw [read_cell _ (by omega) (by omega)]
      refine Eq.trans (congrArg a ?_) (h i hi)
      omega
    · refine .inr (.inr (.inl ⟨p/15,p%15,by omega,by omega,?_⟩))
      intro i hi
      rw [read_cell _ (by omega) (by omega)]
      refine Eq.trans (congrArg a ?_) (h i hi)
      omega
  · rintro (⟨r,c,hr,hc,h⟩|⟨r,c,hr,hc,h⟩|⟨r,c,hr,hc,h⟩|⟨r,c,hr,hc,hc',h⟩)
    · refine ⟨15*r+c,1,by decide,by unfold allowed; omega,?_⟩
      intro i hi
      have q := h i hi
      rw [read_cell _ (by omega) (by omega)] at q
      refine Eq.trans (congrArg a ?_) q
      omega
    · refine ⟨15*r+c,15,by decide,by unfold allowed; omega,?_⟩
      intro i hi
      have q := h i hi
      rw [read_cell _ (by omega) (by omega)] at q
      refine Eq.trans (congrArg a ?_) q
      omega
    · refine ⟨15*r+c,16,by decide,by unfold allowed; omega,?_⟩
      intro i hi
      have q := h i hi
      rw [read_cell _ (by omega) (by omega)] at q
      refine Eq.trans (congrArg a ?_) q
      omega
    · refine ⟨15*r+c,14,by decide,by unfold allowed; omega,?_⟩
      intro i hi
      have q := h i hi
      rw [read_cell _ (by omega) (by omega)] at q
      refine Eq.trans (congrArg a ?_) q
      omega


theorem ex_iff (b w : Cells) (P : Nat → Prop) :
    (∃ x, free b w x ∧ P x) ↔
    ∃ r c, legal (read b) (read w) r c ∧ P (15*r+c) := by
  constructor
  · rintro ⟨x,h,p⟩
    have l := h.1
    refine ⟨x/15,x%15,?_⟩
    rw [valid_coord,show 15*(x/15)+x%15 = x by omega]
    exact ⟨⟨by omega,by omega,h⟩,p⟩
  · rintro ⟨r,c,h,p⟩
    exact ⟨_,(valid_coord.mp h).2.2,p⟩

theorem all_iff (b w : Cells) (P : Nat → Prop) :
    (∀ x, free b w x → P x) ↔
    ∀ r c, legal (read b) (read w) r c → P (15*r+c) := by
  constructor
  · exact fun h _ _ l => h _ (valid_coord.mp l).2.2
  · intro h x hx
    have l := hx.1
    have e : 15*(x/15)+x%15 = x := by omega
    rw [← e]
    exact h _ _ (valid_coord.mpr ⟨by omega,by omega,by rwa [e]⟩)

theorem force_iff (n : Nat) (s : Side) (b w : Cells) :
    ForceBlack n s b w ↔ Force n s (read b) (read w) := by
  induction n generalizing s b w with
  | zero => simp only [ForceBlack,Force,five_iff]
  | succ n ih =>
    rw [ForceBlack.eq_def,Force.eq_def]
    simp only [five_iff]
    apply and_congr_right; intro _
    apply or_congr_right
    cases s
    · simp only
      rw [ex_iff]
      apply exists_congr; intro r
      apply exists_congr; intro c
      apply and_congr_right; intro h
      rw [ih,read_add _ h.1 h.2.1]
    · simp only
      apply and_congr
      · simpa using ex_iff b w (fun _ => True)
      · rw [all_iff]
        apply forall_congr'; intro r
        apply forall_congr'; intro c
        apply forall_congr'; intro h
        rw [ih,read_add _ h.1 h.2.1]

theorem lift_empty (n : Nat) (h : ForceBlack n .black empty empty) :
    Force n .black blank blank := by
  simpa only [read_blank] using (force_iff n .black empty empty).mp h

theorem lift_h8 (h : ForceBlack 80 .white (put empty 112) empty) :
    Force 80 .white (add blank 7 7) blank := by
  have t := (force_iff 80 .white (put empty (15*7+7)) empty).mp h
  rw [read_add _ (by decide) (by decide),read_blank] at t
  exact t

end G15.Board
