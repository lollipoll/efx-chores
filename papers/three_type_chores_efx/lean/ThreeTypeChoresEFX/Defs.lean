/-
  ThreeTypeChoresEFX/Defs.lean
  Exact textbook definitions of 3-agent additive chore fair division,
  complete strong EFX_0, and at-most-3 chore types.
-/
import ThreeTypeChoresEFX.OrderedRing

namespace ThreeTypeChoresEFX

open LinOrdCommRing

/-- Sum of `f : Fin m → R` over all `e : Fin m`. -/
def finSum {R : Type u} [LinOrdCommRing R] : {m : Nat} → (Fin m → R) → R
  | 0, _ => 0
  | _ + 1, f => finSum (fun e : Fin _ => f e.castSucc) + f (Fin.last _)

theorem finSum_add {R : Type u} [LinOrdCommRing R] {m : Nat} (f g : Fin m → R) :
    finSum (fun e => f e + g e) = finSum f + finSum g := by
  induction m with
  | zero => simp [finSum, add_zero]
  | succ m ih =>
    simp only [finSum, ih]
    calc
      (finSum (fun e : Fin m => f e.castSucc) + finSum (fun e : Fin m => g e.castSucc)) +
          (f (Fin.last m) + g (Fin.last m))
          = (finSum (fun e : Fin m => f e.castSucc) + f (Fin.last m)) +
            (finSum (fun e : Fin m => g e.castSucc) + g (Fin.last m)) := by
              rw [add_assoc, ← add_assoc (finSum (fun e : Fin m => g e.castSucc)),
                  add_comm (finSum (fun e : Fin m => g e.castSucc)) (f (Fin.last m)),
                  add_assoc (f (Fin.last m)), ← add_assoc]

theorem finSum_congr {R : Type u} [LinOrdCommRing R] {m : Nat} {f g : Fin m → R}
    (h : ∀ e, f e = g e) : finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun e => h e.castSucc), h (Fin.last m)]

theorem finSum_zero {R : Type u} [LinOrdCommRing R] {m : Nat} :
    finSum (fun _ : Fin m => (0 : R)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [finSum, ih, add_zero]

theorem finSum_nonneg {R : Type u} [LinOrdCommRing R] {m : Nat} {f : Fin m → R}
    (hf : ∀ e, 0 ≤ f e) : 0 ≤ finSum f := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih => exact add_nonneg (ih (fun e => hf e.castSucc)) (hf (Fin.last m))

theorem finSum_le_finSum {R : Type u} [LinOrdCommRing R] {m : Nat} {f g : Fin m → R}
    (h : ∀ e, f e ≤ g e) : finSum f ≤ finSum g := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih => exact add_le_add (ih (fun e => h e.castSucc)) (h (Fin.last m))

theorem castSucc_ne_last {m : Nat} (e : Fin m) : e.castSucc ≠ Fin.last m := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.castSucc, Fin.last] at hv
  have := e.isLt
  omega

/-- Splitting out a single element `e0 : Fin m` from `finSum`. -/
theorem finSum_eq_add_erase {R : Type u} [LinOrdCommRing R] {m : Nat}
    (f : Fin m → R) (e0 : Fin m) :
    finSum f = f e0 + finSum (fun e => if e = e0 then 0 else f e) := by
  induction m with
  | zero => exact Fin.elim0 e0
  | succ m ih =>
    simp only [finSum]
    by_cases hlast : e0 = Fin.last m
    · subst hlast
      simp only [ite_true, add_zero]
      rw [add_comm]
      congr 1
      apply finSum_congr
      intro e
      have hne : e.castSucc ≠ Fin.last m := castSucc_ne_last e
      simp [hne]
    · have hlt : e0.val < m := by
        have := e0.isLt
        have : e0.val ≠ m := fun hv => hlast (Fin.ext hv)
        omega
      let e0' : Fin m := ⟨e0.val, hlt⟩
      have heq : e0'.castSucc = e0 := Fin.ext rfl
      rw [← heq]
      have hne_last : Fin.last m ≠ e0'.castSucc := Ne.symm (castSucc_ne_last e0')
      simp only [hne_last, ite_false]
      have h1 := ih (fun e : Fin m => f e.castSucc) e0'
      rw [h1]
      have hcong : finSum (fun e : Fin m => if e = e0' then 0 else f e.castSucc) =
                   finSum (fun e : Fin m => if e.castSucc = e0'.castSucc then 0 else f e.castSucc) := by
        apply finSum_congr
        intro e
        have hiff : (e = e0') ↔ (e.castSucc = e0'.castSucc) := by
          constructor
          · intro h; rw [h]
          · intro h
            have hv : e.castSucc.val = e0'.castSucc.val := congrArg Fin.val h
            exact Fin.ext hv
        by_cases hc : e = e0'
        · simp [hc]
        · simp [hc, mt hiff.mpr hc]
      rw [hcong, add_assoc]

/-- Cost of bundle `j` as valued by agent `i` under complete allocation `alloc : Fin m → Fin 3`. -/
def bundleCost {R : Type u} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) (alloc : Fin m → Fin 3) (i j : Fin 3) : R :=
  finSum (fun e : Fin m => if alloc e = j then cost i e else 0)

/-- Complete strong EFX_0 for 3 additive chore agents:
    for every pair of agents `i, j` and every chore `e` owned by `i`,
    removing `e` from `i`'s bundle reduces `i`'s cost to at most `i`'s cost for `j`'s bundle.
    (Vacuously holds when `i`'s bundle is empty; includes zero-cost chores and ties.) -/
def IsEFX0 {R : Type u} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) (alloc : Fin m → Fin 3) : Prop :=
  ∀ (i j : Fin 3) (e : Fin m), alloc e = i →
    bundleCost cost alloc i i - cost i e ≤ bundleCost cost alloc i j

/-- An instance has at most 3 chore types if every chore `e : Fin m` has a type `ty e : Fin 3`
    whose cost column is `col · (ty e)` with nonnegative entries. -/
def HasAtMostThreeTypes {R : Type u} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) : Prop :=
  ∃ (col : Fin 3 → Fin 3 → R) (ty : Fin m → Fin 3),
    (∀ i t, 0 ≤ col i t) ∧ (∀ i e, cost i e = col i (ty e))

theorem bundleCost_nonneg {R : Type u} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) (hnn : ∀ i e, 0 ≤ cost i e)
    (alloc : Fin m → Fin 3) (i j : Fin 3) :
    0 ≤ bundleCost cost alloc i j := by
  apply finSum_nonneg
  intro e
  split
  · exact hnn i e
  · exact le_refl 0

/-- Removing an owned chore `e` from agent `i`'s bundle gives `≤ bundleCost i i` when costs are `≥ 0`. -/
theorem bundleCost_sub_le {R : Type u} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) (hnn : ∀ i e, 0 ≤ cost i e)
    (alloc : Fin m → Fin 3) (i : Fin 3) (e : Fin m) :
    bundleCost cost alloc i i - cost i e ≤ bundleCost cost alloc i i := by
  rw [sub_eq_add_neg]
  have h1 := add_le_add_left (neg_nonpos_of_nonneg (hnn i e)) (bundleCost cost alloc i i)
  rwa [add_zero] at h1

/-- Count of items of type `t` owned by agent `j`. -/
def countTypeOwned {m : Nat} (ty : Fin m → Fin 3) (alloc : Fin m → Fin 3) (j t : Fin 3) : Nat :=
  let rec go : (k : Nat) → (k ≤ m) → Nat
    | 0, _ => 0
    | k + 1, hk =>
      let e : Fin m := ⟨k, hk⟩
      go k (Nat.le_of_succ_le hk) + (if alloc e = j ∧ ty e = t then 1 else 0)
  go m (Nat.le_refl m)

/-- Total multiplicity of type `t` in `ty : Fin m → Fin 3`. -/
def countType {m : Nat} (ty : Fin m → Fin 3) (t : Fin 3) : Nat :=
  let rec go : (k : Nat) → (k ≤ m) → Nat
    | 0, _ => 0
    | k + 1, hk =>
      let e : Fin m := ⟨k, hk⟩
      go k (Nat.le_of_succ_le hk) + (if ty e = t then 1 else 0)
  go m (Nat.le_refl m)

end ThreeTypeChoresEFX
