import CheckTree
namespace G15

/-- A piece is useful for *any* realization of its exact bitplanes. -/
def Solved (s : State) : Prop := ∀ {b w}, Valid s b w → Wins s.ply b w
def SolvedList (ss : List State) : Prop := ∀ s ∈ ss, Solved s

def replay : State → List Nat → State
  | s, x :: y :: ms => replay (takeW (takeB s x) y) ms
  | s, _ => s

def prefixState (moves : List Nat) : State := replay initial moves

/-- Use two UTF-8 bytes for each move: U+0100 ... U+01FF. An arbitrary
    bad encoding is harmless logically: correctness holds for *any* tape. -/
def decode (blob : String) : ByteArray := Id.run do
  let bs := blob.toUTF8
  let mut out := ByteArray.emptyWithCapacity (bs.size / 2)
  for i in [0:bs.size/2] do
    let a := bs[2*i]!
    let b := bs[2*i+1]!
    out := out.push ((a % 4)*64 + b%64)
  return out

def accepts (root : State) (blob : String) : Bool :=
  let tape := decode blob
  let n := run tape 114 root 0
  n != 0 && n == tape.size

theorem piece_sound (root : State) (blob : String)
    (ok : accepts root blob = true) : Solved root := by
  intro b w v
  simp only [accepts,Bool.and_eq_true,bne_iff_ne] at ok
  exact run_sound (decode blob) 114 v ok.1

theorem done_nil : SolvedList [] := by intro s h; contradiction
theorem done_cons {s : State} {ss : List State} (a : Solved s) (b : SolvedList ss) :
    SolvedList (s :: ss) := by
  intro t ht
  rcases List.mem_cons.mp ht with e|h
  · exact e.symm ▸ a
  · exact b t h

end G15
