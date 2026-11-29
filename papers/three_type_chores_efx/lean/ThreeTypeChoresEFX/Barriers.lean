/-
  ThreeTypeChoresEFX/Barriers.lean
  Formal Lean 4 proof of Theorem 2:
    Sharp T = 4 Unbounded-Imbalance Phase Transition:
    For every M >= 1, C(M) on counts (1, 1, 12M, 1) admits complete strong EFX_0,
    yet for every M >= 15, EVERY complete strong EFX_0 allocation has type-2 spread
    max |a_i - a_j| >= M - 2, refuting ALL finite-seed equal-padding proofs at T >= 4!
-/
import ThreeTypeChoresEFX.Defs

namespace ThreeTypeChoresEFX

open LinOrdCommRing

/-! ## Theorem 2: Sharp T = 4 Unbounded-Imbalance Barrier -/

/-- Exact 4-type count allocation for `k = (1, 1, 12*M, 1)`:
    `o0, o1, o3 : Fin 3` are the owners of the single copies of types 0, 1, 3,
    and `a0, a1, a2 : Nat` (summing to `12*M`) are the counts of type-2 chores. -/
structure FourTypeAlloc (M : Nat) where
  o0 : Fin 3
  o1 : Fin 3
  o3 : Fin 3
  a0 : Nat
  a1 : Nat
  a2 : Nat
  hsum : a0 + a1 + a2 = 12 * M

/-- Cost matrix `C(M)` on 4 chore types:
    Row 0: (1, M^2, 1, M)
    Row 1: (M^2, 1, 1, M)
    Row 2: (1, M, 1, M^2) -/
def cMat4 (M : Int) (i : Fin 3) (t : Nat) : Int :=
  match i.val, t with
  | 0, 0 => 1
  | 0, 1 => M * M
  | 0, 2 => 1
  | 0, _ => M
  | 1, 0 => M * M
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, _ => M
  | _, 0 => 1
  | _, 1 => M
  | _, 2 => 1
  | _, _ => M * M

def ownerCount {M : Nat} (A : FourTypeAlloc M) (j : Fin 3) : Nat :=
  match j.val with | 0 => A.a0 | 1 => A.a1 | _ => A.a2

/-- Total cost of bundle `j` for agent `i` under `C(M)`. -/
def cost4 {M : Nat} (A : FourTypeAlloc M) (i j : Fin 3) : Int :=
  (if A.o0 = j then cMat4 (Int.ofNat M) i 0 else 0) +
  (if A.o1 = j then cMat4 (Int.ofNat M) i 1 else 0) +
  (if A.o3 = j then cMat4 (Int.ofNat M) i 3 else 0) +
  Int.ofNat (ownerCount A j)

/-- Exact EFX_0 condition for count allocation `A` under `C(M)`:
    every owned chore type in `i`'s bundle can be deleted to bring `i`'s cost `≤ cost4 A i j`. -/
def IsEFX0Count4 {M : Nat} (A : FourTypeAlloc M) : Prop :=
  ∀ i j : Fin 3,
    (A.o0 = i → cost4 A i i - cMat4 (Int.ofNat M) i 0 ≤ cost4 A i j) ∧
    (A.o1 = i → cost4 A i i - cMat4 (Int.ofNat M) i 1 ≤ cost4 A i j) ∧
    (A.o3 = i → cost4 A i i - cMat4 (Int.ofNat M) i 3 ≤ cost4 A i j) ∧
    (0 < ownerCount A i → cost4 A i i - 1 ≤ cost4 A i j)

private theorem int_mul_ge_mul_nat (k M : Nat) (hk : k ≤ M) :
    (k : Int) * (M : Int) ≤ (M : Int) * (M : Int) := by
  have h : k * M ≤ M * M := Nat.mul_le_mul_right M hk
  exact Int.ofNat_le.mpr h

/-- Helper: exhaustive case split on `Fin 3`. -/
private theorem fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) : P x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

@[simp] private theorem ownerCount_0 {M : Nat} (A : FourTypeAlloc M) : ownerCount A 0 = A.a0 := rfl
@[simp] private theorem ownerCount_1 {M : Nat} (A : FourTypeAlloc M) : ownerCount A 1 = A.a1 := rfl
@[simp] private theorem ownerCount_2 {M : Nat} (A : FourTypeAlloc M) : ownerCount A 2 = A.a2 := rfl

@[simp] private theorem cMat4_0_0 (M : Int) : cMat4 M 0 0 = 1 := rfl
@[simp] private theorem cMat4_0_1 (M : Int) : cMat4 M 0 1 = M * M := rfl
@[simp] private theorem cMat4_0_3 (M : Int) : cMat4 M 0 3 = M := rfl
@[simp] private theorem cMat4_1_0 (M : Int) : cMat4 M 1 0 = M * M := rfl
@[simp] private theorem cMat4_1_1 (M : Int) : cMat4 M 1 1 = 1 := rfl
@[simp] private theorem cMat4_1_3 (M : Int) : cMat4 M 1 3 = M := rfl
@[simp] private theorem cMat4_2_0 (M : Int) : cMat4 M 2 0 = 1 := rfl
@[simp] private theorem cMat4_2_1 (M : Int) : cMat4 M 2 1 = M := rfl
@[simp] private theorem cMat4_2_3 (M : Int) : cMat4 M 2 3 = M * M := rfl

/-- Part 1 of Theorem 2: Complete strong EFX_0 ALWAYS exists for every `M ≥ 1`. -/
theorem four_types_efx0_exists (M : Nat) (hM : 1 ≤ M) :
    ∃ A : FourTypeAlloc M, IsEFX0Count4 A := by
  refine ⟨⟨0, 1, 0, 3 * M, 4 * M, 5 * M, by omega⟩, ?_⟩
  intro i j
  have hM2 : 2 * (M : Int) - 1 ≤ (M : Int) * (M : Int) := by
    by_cases h2 : 2 ≤ M
    · have h := int_mul_ge_mul_nat 2 M h2; omega
    · have h1 : M = 1 := by omega
      subst h1; decide
  induction i using fin3_elim <;> induction j using fin3_elim <;>
    (simp only [cost4, ownerCount_0, ownerCount_1, ownerCount_2,
                cMat4_0_0, cMat4_0_1, cMat4_0_3, cMat4_1_0, cMat4_1_1, cMat4_1_3,
                cMat4_2_0, cMat4_2_1, cMat4_2_3,
                show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
                show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
                ite_true, ite_false, Int.ofNat_eq_natCast];
     refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> first | exact absurd h (by decide) | omega)

/-- Part 2 of Theorem 2: For every `M ≥ 15`, EVERY complete strong EFX_0 allocation on `C(M)`
    has type-2 spread `max |a_i - a_j| ≥ M - 2` (unbounded imbalance as `M → ∞`!). -/
theorem four_types_unbounded_imbalance (M : Nat) (hM : 15 ≤ M)
    (A : FourTypeAlloc M) (hefx : IsEFX0Count4 A) :
    ((M : Int) - 2 ≤ (A.a1 : Int) - (A.a0 : Int)) ∨
    ((M : Int) - 2 ≤ (A.a0 : Int) - (A.a1 : Int)) ∨
    ((M : Int) - 2 ≤ (A.a2 : Int) - (A.a0 : Int)) ∨
    ((M : Int) - 2 ≤ (A.a0 : Int) - (A.a2 : Int)) ∨
    ((M : Int) - 2 ≤ (A.a2 : Int) - (A.a1 : Int)) ∨
    ((M : Int) - 2 ≤ (A.a1 : Int) - (A.a2 : Int)) := by
  have hsum : (A.a0 : Int) + (A.a1 : Int) + (A.a2 : Int) = 12 * (M : Int) := by
    have := A.hsum; omega
  have hM2 : 15 * (M : Int) ≤ (M : Int) * (M : Int) := int_mul_ge_mul_nat 15 M hM
  -- Step 1: Rule out the 3 heavy-chore self-assignments (`o1 ≠ 0`, `o0 ≠ 1`, `o3 ≠ 2`).
  have ho1_ne0 : A.o1 ≠ 0 := by
    intro ho1
    by_cases ha0 : 0 < A.a0
    · have h01 := (hefx 0 1).2.2.2 ha0
      simp only [cost4, ownerCount_0, ownerCount_1, cMat4_0_0, cMat4_0_1, cMat4_0_3,
                 ho1, ite_true, show (0 : Fin 3) ≠ 1 by decide, ite_false, Int.ofNat_eq_natCast] at h01
      split at h01 <;> split at h01 <;> split at h01 <;> split at h01 <;> omega
    · have ha0z : A.a0 = 0 := by omega
      by_cases ho0 : A.o0 = 0
      · have h01 := (hefx 0 1).1 ho0
        simp only [cost4, ownerCount_0, ownerCount_1, cMat4_0_0, cMat4_0_1, cMat4_0_3,
                   ho0, ho1, ha0z, ite_true, show (0 : Fin 3) ≠ 1 by decide, ite_false, Int.ofNat_eq_natCast] at h01
        split at h01 <;> split at h01 <;> omega
      · by_cases ho3 : A.o3 = 0
        · have h01 := (hefx 0 1).2.2.1 ho3
          simp only [cost4, ownerCount_0, ownerCount_1, cMat4_0_0, cMat4_0_1, cMat4_0_3,
                     ho3, ho1, ha0z, ite_true, show (0 : Fin 3) ≠ 1 by decide, ite_false, Int.ofNat_eq_natCast] at h01
          split at h01 <;> split at h01 <;> omega
        · have ha1_le : (A.a1 : Int) ≤ 2 := by
            by_cases ha1 : 0 < A.a1
            · have h10 := (hefx 1 0).2.2.2 ha1
              simp only [cost4, ownerCount_0, ownerCount_1, cMat4_1_0, cMat4_1_1, cMat4_1_3,
                         ho1, ho0, ho3, ha0z, ite_true, ite_false, show (0 : Fin 3) ≠ 1 by decide, Int.ofNat_eq_natCast] at h10
              split at h10 <;> split at h10 <;> omega
            · omega
          have ha2_le : (A.a2 : Int) ≤ (M : Int) + 1 := by
            by_cases ha2 : 0 < A.a2
            · have h20 := (hefx 2 0).2.2.2 ha2
              simp only [cost4, ownerCount_0, ownerCount_2, cMat4_2_0, cMat4_2_1, cMat4_2_3,
                         ho1, ho0, ho3, ha0z, ite_true, ite_false, show (0 : Fin 3) ≠ 2 by decide, Int.ofNat_eq_natCast] at h20
              split at h20 <;> split at h20 <;> omega
            · omega
          omega
  have ho0_ne1 : A.o0 ≠ 1 := by
    intro ho0
    by_cases ha1 : 0 < A.a1
    · have h10 := (hefx 1 0).2.2.2 ha1
      simp only [cost4, ownerCount_0, ownerCount_1, cMat4_1_0, cMat4_1_1, cMat4_1_3,
                 ho0, ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false, Int.ofNat_eq_natCast] at h10
      repeat split at h10
      all_goals omega
    · have ha1z : A.a1 = 0 := by omega
      by_cases ho1 : A.o1 = 1
      · have h10 := (hefx 1 0).2.1 ho1
        simp only [cost4, ownerCount_0, ownerCount_1, cMat4_1_0, cMat4_1_1, cMat4_1_3,
                   ho0, ho1, ha1z, ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false, Int.ofNat_eq_natCast] at h10
        repeat split at h10
        all_goals omega
      · by_cases ho3 : A.o3 = 1
        · have h10 := (hefx 1 0).2.2.1 ho3
          simp only [cost4, ownerCount_0, ownerCount_1, cMat4_1_0, cMat4_1_1, cMat4_1_3,
                     ho0, ho3, ha1z, ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false, Int.ofNat_eq_natCast] at h10
          repeat split at h10
          all_goals omega
        · have ha0_le : (A.a0 : Int) ≤ 2 := by
            by_cases ha0 : 0 < A.a0
            · have h01 := (hefx 0 1).2.2.2 ha0
              simp only [cost4, ownerCount_0, ownerCount_1, cMat4_0_0, cMat4_0_1, cMat4_0_3,
                         ho0, ho1, ho3, ha1z, ite_true, ite_false, show (1 : Fin 3) ≠ 0 by decide, Int.ofNat_eq_natCast] at h01
              repeat split at h01
              all_goals omega
            · omega
          have ha2_le : (A.a2 : Int) ≤ 2 := by
            by_cases ha2 : 0 < A.a2
            · have h21 := (hefx 2 1).2.2.2 ha2
              simp only [cost4, ownerCount_1, ownerCount_2, cMat4_2_0, cMat4_2_1, cMat4_2_3,
                         ho0, ho1, ho3, ha1z, ite_true, ite_false, show (1 : Fin 3) ≠ 2 by decide, Int.ofNat_eq_natCast] at h21
              repeat split at h21
              all_goals omega
            · omega
          omega
  have ho3_ne2 : A.o3 ≠ 2 := by
    intro ho3
    by_cases ha2 : 0 < A.a2
    · have h20 := (hefx 2 0).2.2.2 ha2
      simp only [cost4, ownerCount_0, ownerCount_2, cMat4_2_0, cMat4_2_1, cMat4_2_3,
                 ho3, ite_true, show (2 : Fin 3) ≠ 0 by decide, ite_false, Int.ofNat_eq_natCast] at h20
      repeat split at h20
      all_goals omega
    · have ha2z : A.a2 = 0 := by omega
      by_cases ho0 : A.o0 = 2
      · have h20 := (hefx 2 0).1 ho0
        simp only [cost4, ownerCount_0, ownerCount_2, cMat4_2_0, cMat4_2_1, cMat4_2_3,
                   ho0, ho3, ha2z, ite_true, show (2 : Fin 3) ≠ 0 by decide, ite_false, Int.ofNat_eq_natCast] at h20
        repeat split at h20
        all_goals omega
      · by_cases ho1 : A.o1 = 2
        · have h20 := (hefx 2 0).2.1 ho1
          simp only [cost4, ownerCount_0, ownerCount_2, cMat4_2_0, cMat4_2_1, cMat4_2_3,
                     ho1, ho3, ha2z, ite_true, show (2 : Fin 3) ≠ 0 by decide, ite_false, Int.ofNat_eq_natCast] at h20
          repeat split at h20
          all_goals omega
        · have ha0_le : (A.a0 : Int) ≤ (M : Int) + 1 := by
            by_cases ha0 : 0 < A.a0
            · have h02 := (hefx 0 2).2.2.2 ha0
              simp only [cost4, ownerCount_0, ownerCount_2, cMat4_0_0, cMat4_0_1, cMat4_0_3,
                         ho0, ho1, ho3, ha2z, ite_true, ite_false, show (2 : Fin 3) ≠ 0 by decide, Int.ofNat_eq_natCast] at h02
              repeat split at h02
              all_goals omega
            · omega
          have ha1_le : (A.a1 : Int) ≤ (M : Int) + 1 := by
            by_cases ha1 : 0 < A.a1
            · have h12 := (hefx 1 2).2.2.2 ha1
              simp only [cost4, ownerCount_1, ownerCount_2, cMat4_1_0, cMat4_1_1, cMat4_1_3,
                         ho0, ho1, ho3, ha2z, ite_true, ite_false, show (2 : Fin 3) ≠ 1 by decide, Int.ofNat_eq_natCast] at h12
              repeat split at h12
              all_goals omega
            · omega
          omega
  -- Step 2: Exhaust all 8 remaining placements of `(o0 ∈ {0,2}, o1 ∈ {1,2}, o3 ∈ {0,1})`!
  rcases A with ⟨o0, o1, o3, a0, a1, a2, hsum'⟩
  dsimp only at ho1_ne0 ho0_ne1 ho3_ne2 hsum hefx ⊢
  induction o0 using fin3_elim <;> induction o1 using fin3_elim <;> induction o3 using fin3_elim
  all_goals try exact absurd rfl ho1_ne0
  all_goals try exact absurd rfl ho0_ne1
  all_goals try exact absurd rfl ho3_ne2
  -- 1. (0, 1, 0)
  · have h02 := (hefx 0 2).1 rfl
    simp only [cost4, ownerCount_0, ownerCount_2, cMat4_0_0, cMat4_0_1, cMat4_0_3,
               ite_true, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
               show (1 : Fin 3) ≠ 2 by decide, ite_false, Int.ofNat_eq_natCast] at h02
    right; right; left; omega
  -- 2. (0, 1, 1)
  · have h12 := (hefx 1 2).2.1 rfl
    simp only [cost4, ownerCount_1, ownerCount_2, cMat4_1_0, cMat4_1_1, cMat4_1_3,
               ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
               show (1 : Fin 3) ≠ 2 by decide, ite_false, Int.ofNat_eq_natCast] at h12
    right; right; right; right; left; omega
  -- 3. (0, 2, 0)
  · have h01 := (hefx 0 1).1 rfl
    simp only [cost4, ownerCount_0, ownerCount_1, cMat4_0_0, cMat4_0_1, cMat4_0_3,
               ite_true, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide,
               show (2 : Fin 3) ≠ 1 by decide, ite_false, Int.ofNat_eq_natCast] at h01
    left; omega
  -- 4. (0, 2, 1)
  · by_cases ha2 : 0 < a2
    · have h20 := (hefx 2 0).2.2.2 ha2
      simp only [cost4, ownerCount_0, ownerCount_2, cMat4_2_0, cMat4_2_1, cMat4_2_3,
                 ite_true, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
                 show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
                 ite_false, Int.ofNat_eq_natCast] at h20
      right; right; right; left; omega
    · by_cases hbig : (M : Int) - 2 ≤ (a0 : Int) - (a2 : Int)
      · right; right; right; left; exact hbig
      · right; right; right; right; right; omega
  -- 5. (2, 1, 0)
  · by_cases ha0 : 0 < a0
    · have h02 := (hefx 0 2).2.2.2 ha0
      simp only [cost4, ownerCount_0, ownerCount_2, cMat4_0_0, cMat4_0_1, cMat4_0_3,
                 ite_true, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
                 show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
                 ite_false, Int.ofNat_eq_natCast] at h02
      right; right; left; omega
    · by_cases hbig : (M : Int) - 2 ≤ (a1 : Int) - (a0 : Int)
      · left; exact hbig
      · right; right; left; omega
  -- 6. (2, 1, 1)
  · have h10 := (hefx 1 0).2.1 rfl
    simp only [cost4, ownerCount_0, ownerCount_1, cMat4_1_0, cMat4_1_1, cMat4_1_3,
               ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
               show (2 : Fin 3) ≠ 1 by decide, ite_false, Int.ofNat_eq_natCast] at h10
    right; left; omega
  -- 7. (2, 2, 0)
  · have h21 := (hefx 2 1).1 rfl
    simp only [cost4, ownerCount_1, ownerCount_2, cMat4_2_0, cMat4_2_1, cMat4_2_3,
               ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
               show (2 : Fin 3) ≠ 1 by decide, ite_false, Int.ofNat_eq_natCast] at h21
    right; right; right; right; right; omega
  -- 8. (2, 2, 1)
  · have h20 := (hefx 2 0).1 rfl
    simp only [cost4, ownerCount_0, ownerCount_2, cMat4_2_0, cMat4_2_1, cMat4_2_3,
               ite_true, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
               show (2 : Fin 3) ≠ 0 by decide, ite_false, Int.ofNat_eq_natCast] at h20
    right; right; right; left; omega

end ThreeTypeChoresEFX
