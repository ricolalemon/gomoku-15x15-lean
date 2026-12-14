import Piece
open G15

/- Small tests, not imported by the proof. A: a literal move to an open four.
  B: same shape but White has four. C: Black can fork but a White counter
  requires an explicit branch. H8=112, g8=111, i8=113, j8=114. -/
namespace Checks

def code (xs : List Nat) : String := String.ofList (xs.map fun x => Char.ofNat (256+x))
def ok (s : State) (xs : List Nat) := accepts s (code xs)
def quiet : State := prefixState [111,0,112,21,113,33]
def whiteFour : State := prefixState [111,0,112,1,113,2,80,3]
def forkBase : State := prefixState [111,0,112,21,97,33,127,46]
def race : State := prefixState [111,0,112,1,97,2,127,46]

def examples : List (String × Bool) :=
  [("codec", (decode (code (List.range 256))).data.toList.map UInt8.toNat == List.range 256),
   ("open four", ok quiet [114]),
   ("truncated", !ok quiet []),
   ("occupied Black", !ok quiet [112]),
   ("occupied White", !ok quiet [21]),
   ("extra byte", !ok quiet [114,22]),
   ("out of range", !ok quiet [225]),
   ("missing White branch", !ok initial [112]),
   ("White wins before Black", !ok whiteFour [114]),
   ("no link token", !ok quiet [255]),
   ("wrong state", !ok initial [114]),
   ("two disjoint forks", ok forkBase [113]),
   ("must answer White counter", !ok race [113]),
   ("last instant", ok {quiet with ply:=deadline-3} [114]),
   ("too late to finish four", !ok {quiet with ply:=deadline-2} [114]),
   ("too late to finish fork", !ok {forkBase with ply:=deadline-4} [113])]

#eval examples.filter (fun z => !z.2)
example : examples.all Prod.snd = true := by native_decide
end Checks
