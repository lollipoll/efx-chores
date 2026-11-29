import ThreeExc.Farkas

namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing

variable {R : Type u} [LinOrdCommRing R]

scoped instance : Lean.Grind.IntModule R where
  add_zero := add_zero
  add_assoc := add_assoc
  add_comm := add_comm
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  nsmul := ⟨nsmul⟩
  zsmul := ⟨zsmul⟩
  zero_zsmul := fun _ => rfl
  one_zsmul := zero_add
  add_zsmul := zsmul_add_left
  zsmul_natCast_eq_nsmul := fun _ _ => rfl

scoped instance : Std.IsLinearOrder R where
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  le_antisymm := fun _ _ => le_antisymm
  le_total := le_total

scoped instance : Std.LawfulOrderLT R where lt_iff := lt_iff_le_not_le
scoped instance : Lean.Grind.OrderedAdd R where
  add_le_left_iff := fun c => ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩

abbrev Agent := Fin 3
abbrev Triple (α : Type u) := α × α × α

def get3 (v : Triple α) (i : Agent) : α :=
  if i = 0 then v.1 else if i = 1 then v.2.1 else v.2.2

def tab3 (f : Agent → α) : Triple α := (f 0, f 1, f 2)
theorem get_tab (f : Agent → α) (i : Agent) : get3 (tab3 f) i = f i := by
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl

inductive Kind | bulk | a | b | z deriving DecidableEq, Repr, Inhabited
abbrev Seed := Triple Nat × Triple Agent
abbrev Row (R : Type u) := Kind → R

def cnt (s : Seed) := get3 s.1
def owner (s : Seed) := get3 s.2
def size (s : Seed) := s.1.1 + s.1.2.1 + s.1.2.2
def has (s : Seed) (i : Agent) : Kind → Bool
  | .bulk => cnt s i > 0
  | .a => owner s 0 == i
  | .b => owner s 1 == i
  | .z => owner s 2 == i

def held [Zero α] (s : Seed) (j : Agent) (t : Agent) (v : α) : α :=
  if owner s t = j then v else 0

def total (s : Seed) (p : Row R) (j : Agent) : R :=
  nsmul (cnt s j) (p .bulk) + held s j 0 (p .a) + held s j 1 (p .b) + held s j 2 (p .z)

def RowFair (s : Seed) (p : Row R) (i : Agent) (virtual : Bool := false) : Prop :=
  ∀ j e, (has s i e || (e == .bulk && virtual)) = true →
    total s p i - p e ≤ total s p j

abbrev Fair (s : Seed) (p : Agent → Row R) := ∀ i, RowFair s (p i) i

theorem total_nonneg (s : Seed) (p : Row R) (hp : ∀ e, 0 ≤ p e) (j : Agent) :
    0 ≤ total s p j := by
  have hh (t : Agent) (e : Kind) : 0 ≤ held s j t (p e) := by
    unfold held
    split <;> first | exact hp _ | exact le_refl _
  exact add_nonneg (add_nonneg (add_nonneg (nsmul_nonneg _ (hp _)) (hh _ _)) (hh _ _)) (hh _ _)

end ThreeExc
