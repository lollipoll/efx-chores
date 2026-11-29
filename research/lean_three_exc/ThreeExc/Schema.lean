import ThreeExc.Model

namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing
abbrev Form := Triple Int
structure Domain where
  mixed : Bool
  shift : Nat
  pad : Nat
  residue : Nat
  small : Nat -- 3 denotes an unrestricted personal domain.
  deriving DecidableEq, Repr

def Domain.base (d : Domain) := 2*d.shift + 3*d.pad + d.residue
def Domain.virtual (d : Domain) (s : Seed) (i : Agent) : Bool :=
  !d.mixed || d.pad == 1 || (d.shift == 1 && owner s 2 != i)

def plusF (a b : Form) : Form := (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2)
def negF (a : Form) : Form := (-a.1,-a.2.1,-a.2.2)
def timesF (n : Nat) (a : Form) : Form := (n*a.1,n*a.2.1,n*a.2.2)

def prices (d : Domain) (i : Agent) : Kind → Form
  | .bulk => (0,0,1)
  | .a => if i == 0 then (0,0,0) else if i == 1 || !d.mixed then (1,0,0) else (0,0,1)
  | .b => if i == 1 then (0,0,0) else if i == 0 then (1,0,0)
    else if d.mixed then (0,0,1) else (0,1,0)
  | .z => if i == 2 && !d.mixed then (0,0,0) else (0,1,d.shift)

def evalF {R : Type u} [LinOrdCommRing R] (x y u : R) (f : Form) : R :=
  linForm f.1 f.2.1 f.2.2 x y u

def totalF (s : Seed) (p : Kind → Form) (j : Agent) : Form :=
  plusF (plusF (plusF (timesF (cnt s j) (p .bulk))
    (if owner s 0 = j then p .a else (0,0,0)))
    (if owner s 1 = j then p .b else (0,0,0)))
    (if owner s 2 = j then p .z else (0,0,0))

def margin (s : Seed) (p : Kind → Form) (i j : Agent) (e : Kind) : Form :=
  plusF (plusF (totalF s p i) (negF (p e))) (negF (totalF s p j))

def agents : List Agent := [0,1,2]
def kinds : List Kind := [.bulk,.a,.b,.z]
def margins (d : Domain) (s : Seed) (i : Agent) : List Form :=
  agents.flatMap fun j => (kinds.filter fun e => has s i e || (e == .bulk && d.virtual s i)).map
    (margin s (prices d i) i j)

def walls (d : Domain) (i : Agent) : List Form :=
  [(-1,0,0), (0,-1,if d.mixed && i == 2 && d.shift == 0 then 1 else 0)] ++
  (if d.small == i.val then [(0,1,-1)] else []) ++
  (if d.mixed && i == 2 then [(1,0,0)] else [])

abbrev Witness := Nat × Nat × List Nat
abbrev Claims := List (Seed × List Witness)
inductive Tree
  | leaf (claims : Claims)
  | node (wall : Form) (left right : Tree)

abbrev Entry := Domain × Triple Tree
end ThreeExc
