import ThreeExc.Schema

namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing
variable {R : Type u} [LinOrdCommRing R]

def liftSeed (s : Seed) (g t : Nat) : Seed :=
  (tab3 (fun j => cnt s j + g + (if owner s 2 = j then 0 else t)), s.2)

def liftPrice (p : Row R) (t : Nat) : Row R
  | .z => p .z + nsmul t (p .bulk)
  | e => p e

theorem lift_count (s : Seed) (g t : Nat) (j : Agent) :
    cnt (liftSeed s g t) j = cnt s j + g + (if owner s 2 = j then 0 else t) :=
  get_tab ..

@[simp] theorem lift_owner (s : Seed) (g t : Nat) : owner (liftSeed s g t) = owner s := rfl

theorem lift_size (s : Seed) (g t : Nat) :
    size (liftSeed s g t) = size s + 3*g + 2*t := by
  have h (v : Seed) : size v = cnt v 0 + cnt v 1 + cnt v 2 := rfl
  simp only [h, lift_count]
  generalize owner s 2 = o
  match o with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp <;> omega

theorem lift_total (s : Seed) (p : Row R) (g t : Nat) (j : Agent) :
    total (liftSeed s g t) (liftPrice p t) j =
    total s p j + nsmul g (p .bulk) + nsmul t (p .bulk) := by
  simp only [total,lift_count,liftPrice,add_nsmul,held,lift_owner]
  change _ + (if owner s 2 = j then _ else _) = _
  by_cases hz : owner s 2 = j
  · simp only [hz,ite_true,nsmul]
    grind
  · simp only [hz,ite_false]
    grind

/-- Support includes any bulk that may appear for the first time during a lift. -/
theorem equal_and_shift_lift_efx0 (s : Seed) (p : Row R) (i : Agent) (g t : Nat)
    (v : Bool) (hu : 0 ≤ p .bulk) (h : RowFair s p i v)
    (hg : 0 < g → v) (ht : 0 < t → owner s 2 ≠ i → v) :
    RowFair (liftSeed s g t) (liftPrice p t) i := by
  intro j e he
  have hv : (has s i e || (e == .bulk && v)) = true := by
    cases e with
    | bulk =>
      simp only [has,Bool.and_false,Bool.or_false,lift_count,decide_eq_true_eq] at he
      by_cases hp : 0 < cnt s i
      · simp [has,hp]
      have hv : v = true := by
        by_cases hgp : 0 < g
        · exact hg hgp
        by_cases ho : owner s 2 = i
        · simp [ho] at he; omega
        · apply ht _ ho
          simp [ho] at he
          omega
      simp [hv]
    | a | b | z => exact he
  have hprev := h j e hv
  rw [lift_total,lift_total]
  have hh := nsmul_nonneg t hu
  cases e <;> simp only [liftPrice] <;> grind

end ThreeExc
