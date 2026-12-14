import Std

/-!
Finite freestyle Gomoku. (row, column) ↦ 15 * row + column, zero-based.
No turn may pass. A window contained in an overline counts.
This file is independent of the search program and of the certificate format.
-/
namespace G15

abbrev Cells := Nat → Bool

def put (b : Cells) (x : Nat) : Cells := fun z => z == x || b z
def free (b w : Cells) (x : Nat) : Prop := x < 225 ∧ b x = false ∧ w x = false

def windows : List (List Nat) :=
  (List.range 225).flatMap fun x =>
    [1, 14, 15, 16].filterMap fun d =>
      if x + 4*d < 225 ∧ (d = 15 ∨ (d = 14 ∧ x%15 ≥ 4) ∨
          (d ≠ 14 ∧ x%15 < 11)) then
        some [x, x+d, x+2*d, x+3*d, x+4*d]
      else none

def Five (b : Cells) : Prop := ∃ l ∈ windows, ∀ x ∈ l, b x = true

/-- Bound in total plies from the empty board. The Wins index may
    include an initial nonnegative charge for a stricter time bound. -/
def deadline : Nat := 81

/-- A finite winning strategy from a Black turn. Every continuation after x
    must either finish at x or allow at least one reply, with no winning White
    reply, and a new winning strategy against each legal White reply.
    If a tactic exits early at a position that already has black five, we take
    the immediate win, not a continuation. -/
inductive Wins : Nat → Cells → Cells → Prop where
  | finish {d : Nat} {b w : Cells} (x : Nat) (legal : free b w x) (h : Five (put b x))
      (inTime : d < deadline) : Wins d b w
  | move {d : Nat} {b w : Cells} (x : Nat) (legal : free b w x) (notYet : ¬ Five (put b x))
      (ex : ∃ y, free (put b x) w y)
      (safe : ∀ y, free (put b x) w y → ¬ Five (put w y))
      (next : ∀ y, free (put b x) w y → Wins (d+2) (put b x) (put w y)) : Wins d b w

def empty : Cells := fun _ => false

def FirstCenter : Prop :=
  free empty empty 112 ∧
  (∃ y, free (put empty 112) empty y) ∧
  ∀ y, free (put empty 112) empty y →
    ¬ Five (put empty y) ∧ Wins 2 (put empty 112) (put empty y)


theorem win_now {d : Nat} {b w : Cells} {x : Nat} (hx : free b w x) (hf : Five (put b x))
    (time : d < deadline) : Wins d b w := .finish x hx hf time

theorem wins_step {d : Nat} {b w : Cells} {x : Nat} (time : d < deadline) (hx : free b w x)
    (ex : ∃ y, free (put b x) w y)
    (safe : ∀ y, free (put b x) w y → ¬ Five (put w y))
    (next : ∀ y, free (put b x) w y → Wins (d+2) (put b x) (put w y)) : Wins d b w :=
  by
    by_cases h : Five (put b x)
    · exact .finish x hx h time
    · exact .move x hx h ex safe next

theorem center_wins (h : FirstCenter) : Wins 0 empty empty :=
  wins_step (by decide : 0 < deadline) h.1 h.2.1 (fun y hy => (h.2.2 y hy).1) (fun y hy => (h.2.2 y hy).2)

theorem free_before_w {b w : Cells} {x y : Nat} (h : free b (put w y) x) :
    free b w x := by
  simp [free, put] at *
  exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem free_after_w {b w : Cells} {x y : Nat}
    (h : free b w x) (ne : x ≠ y) : free b (put w y) x :=
  ⟨h.1, h.2.1, by simp [put, ne, h.2.2]⟩

theorem free_after_b {b w : Cells} {x y : Nat}
    (h : free b w x) (ne : x ≠ y) : free (put b y) w x :=
  ⟨h.1, by simp [put, ne, h.2.1], h.2.2⟩

end G15
