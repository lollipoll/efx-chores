/-
  ThreeTypeChoresEFX/MainTheorem.lean
  Complete, zero-sorry, zero-Mathlib Lean 4 formalization of:
    Theorem 1: Every 3-agent additive chore instance with at most 3 chore types
               admits a complete strong EFX_0 allocation (for ALL m and ALL
               nonnegative costs in any linearly ordered commutative ring R,
               including Z, Q, and R).
    Theorem 2: Sharp T = 4 Unbounded-Imbalance Barrier (re-exported from Barriers).
-/
import ThreeTypeChoresEFX.OrderedRing
import ThreeTypeChoresEFX.Defs
import ThreeTypeChoresEFX.Insertion
import ThreeTypeChoresEFX.CertEngine
import ThreeTypeChoresEFX.Barriers

namespace ThreeTypeChoresEFX

open LinOrdCommRing

section MainProof

variable {R : Type u} [LinOrdCommRing R]

private theorem fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) : P x := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

/-! ## Step 1: Constructing a Concrete Item Allocation from Exact Count Splits -/

/-- Count of items `e' < e` (in `Fin m`) having `ty e' = t`. -/
def typeRankBefore {m : Nat} (ty : Fin m → Fin 3) (t : Fin 3) : (k : Nat) → (k ≤ m) → Nat
  | 0, _ => 0
  | k + 1, hk =>
    typeRankBefore ty t k (Nat.le_of_succ_le hk) + (if ty ⟨k, hk⟩ = t then 1 else 0)

/-- Assigns item `e : Fin m` of type `t = ty e` to agent `0`, `1`, or `2` according to its
    within-type rank and target counts `(z 0 t, z 1 t, z 2 t)`. -/
def allocFromCounts {m : Nat} (ty : Fin m → Fin 3) (z : Fin 3 → Fin 3 → Nat) : Fin m → Fin 3 :=
  fun e =>
    let t := ty e
    let r := typeRankBefore ty t e.val (Nat.le_of_lt e.isLt)
    if r < z 0 t then 0
    else if r < z 0 t + z 1 t then 1
    else 2

theorem countType_succ {m : Nat} (ty : Fin (m + 1) → Fin 3) (t : Fin 3) :
    countType ty t = countType (fun e : Fin m => ty e.castSucc) t + (if ty (Fin.last m) = t then 1 else 0) := by
  unfold countType
  have hgo : ∀ (k : Nat) (hk : k ≤ m),
      countType.go ty t k (Nat.le_trans hk (Nat.le_succ m)) =
      countType.go (fun e : Fin m => ty e.castSucc) t k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [countType.go]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl
  simp only [countType.go]
  rw [hgo m (Nat.le_refl m)]
  rfl

theorem typeRankBefore_eq_countType {m : Nat} (ty : Fin m → Fin 3) (t : Fin 3) :
    typeRankBefore ty t m (Nat.le_refl m) = countType ty t := by
  unfold countType
  have hgo : ∀ (k : Nat) (hk : k ≤ m), typeRankBefore ty t k hk = countType.go ty t k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [typeRankBefore, countType.go, ih (Nat.le_of_succ_le hk)]
  exact hgo m (Nat.le_refl m)

theorem typeRankBefore_lt_countType {m : Nat} (ty : Fin m → Fin 3) (e : Fin m) :
    typeRankBefore ty (ty e) e.val (Nat.le_of_lt e.isLt) < countType ty (ty e) := by
  rw [← typeRankBefore_eq_countType]
  have hmono : ∀ (k : Nat) (hk : k ≤ m), e.val < k →
      typeRankBefore ty (ty e) e.val (Nat.le_of_lt e.isLt) < typeRankBefore ty (ty e) k hk := by
    intro k hk hlt
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [typeRankBefore]
      by_cases hek : e.val = k
      · have hEq : (⟨k, hk⟩ : Fin m) = e := Fin.ext hek.symm
        rw [hEq, ite_eq_left rfl]
        have htr : typeRankBefore ty (ty e) e.val (Nat.le_of_lt e.isLt) =
                   typeRankBefore ty (ty e) k (Nat.le_of_succ_le hk) := by
          subst hek; rfl
        rw [htr]; omega
      · have hlt' : e.val < k := by omega
        have h1 := ih (Nat.le_of_succ_le hk) hlt'
        omega
  exact hmono m (Nat.le_refl m) e.isLt

/-- Exact bundle cost under `allocFromCounts`: equals `∑_t z(j, t) * col(i, t)`. -/
theorem bundleCost_allocFromCounts {m : Nat}
    (col : Fin 3 → Fin 3 → R) (ty : Fin m → Fin 3) (z : Fin 3 → Fin 3 → Nat)
    (hsum : ∀ t : Fin 3, z 0 t + z 1 t + z 2 t = countType ty t) (i j : Fin 3) :
    bundleCost (fun a e => col a (ty e)) (allocFromCounts ty z) i j =
      nsmul (z j 0) (col i 0) + nsmul (z j 1) (col i 1) + nsmul (z j 2) (col i 2) := by
  -- Prove a stronger invariant: for any `k ≤ m`, the prefix sum of `allocFromCounts` over `0..k-1`
  -- counts `min(max(r_k - start, 0), len)` copies of each type `t`!
  let startOf (j t : Fin 3) : Nat :=
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => z 0 t
    | ⟨2, _⟩ => z 0 t + z 1 t
  let ownedInPrefix (k : Nat) (hk : k ≤ m) (j t : Fin 3) : Nat :=
    min (typeRankBefore ty t k hk - startOf j t) (z j t)
  have hprefix : ∀ (k : Nat) (hk : k ≤ m),
      finSum (fun e : Fin k =>
        if allocFromCounts ty z ⟨e.val, Nat.lt_of_lt_of_le e.isLt hk⟩ = j
        then col i (ty ⟨e.val, Nat.lt_of_lt_of_le e.isLt hk⟩) else 0) =
      nsmul (ownedInPrefix k hk j 0) (col i 0) +
      nsmul (ownedInPrefix k hk j 1) (col i 1) +
      nsmul (ownedInPrefix k hk j 2) (col i 2) := by
    intro k hk
    induction k with
    | zero =>
      simp [finSum, ownedInPrefix, typeRankBefore, nsmul, add_zero]
    | succ k ih =>
      simp only [finSum]
      have hprev_eq :
          finSum (fun e : Fin k =>
            if allocFromCounts ty z ⟨e.castSucc.val, Nat.lt_of_lt_of_le e.castSucc.isLt hk⟩ = j
            then col i (ty ⟨e.castSucc.val, Nat.lt_of_lt_of_le e.castSucc.isLt hk⟩) else 0) =
          finSum (fun e : Fin k =>
            if allocFromCounts ty z ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_of_succ_le hk)⟩ = j
            then col i (ty ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_of_succ_le hk)⟩) else 0) := by
        apply finSum_congr; intro e; rfl
      rw [hprev_eq, ih (Nat.le_of_succ_le hk)]
      let eLast : Fin m := ⟨k, hk⟩
      let tLast := ty eLast
      let r := typeRankBefore ty tLast k (Nat.le_of_succ_le hk)
      have hrank_lt : r < countType ty tLast := typeRankBefore_lt_countType ty eLast
      have htot : z 0 tLast + z 1 tLast + z 2 tLast = countType ty tLast := hsum tLast
      -- Determine whether `allocFromCounts ty z eLast = j`
      have hstep : ∀ t : Fin 3,
          ownedInPrefix (k + 1) hk j t =
          ownedInPrefix k (Nat.le_of_succ_le hk) j t +
            (if t = tLast ∧ allocFromCounts ty z eLast = j then 1 else 0) := by
        intro t
        dsimp only [ownedInPrefix, typeRankBefore]
        by_cases htt : t = tLast
        · subst htt
          simp only [true_and]
          dsimp only [allocFromCounts, startOf, eLast, tLast] at *
          simp only [ite_true]
          have hstep_arith : ∀ (rv a b c : Nat), rv < a + b + c →
              (min (rv + 1 - 0) a = min (rv - 0) a + (if (if rv < a then (0 : Fin 3) else if rv < a + b then 1 else 2) = 0 then 1 else 0)) ∧
              (min (rv + 1 - a) b = min (rv - a) b + (if (if rv < a then (0 : Fin 3) else if rv < a + b then 1 else 2) = 1 then 1 else 0)) ∧
              (min (rv + 1 - (a + b)) c = min (rv - (a + b)) c + (if (if rv < a then (0 : Fin 3) else if rv < a + b then 1 else 2) = 2 then 1 else 0)) := by
            intro rv a b c hlt
            refine ⟨?_, ?_, ?_⟩
            · by_cases h0 : rv < a
              · simp [h0]; omega
              · by_cases h1 : rv < a + b
                · simp [h0, h1]; omega
                · simp [h0, h1]; omega
            · by_cases h0 : rv < a
              · simp [h0]; omega
              · by_cases h1 : rv < a + b
                · simp [h0, h1]; omega
                · simp [h0, h1]; omega
            · by_cases h0 : rv < a
              · simp [h0]; omega
              · by_cases h1 : rv < a + b
                · simp [h0, h1]; omega
                · simp [h0, h1]; omega
          have hlt_abc : typeRankBefore ty (ty ⟨k, hk⟩) k (Nat.le_of_succ_le hk) <
                         z 0 (ty ⟨k, hk⟩) + z 1 (ty ⟨k, hk⟩) + z 2 (ty ⟨k, hk⟩) := by
            rw [htot]; exact hrank_lt
          have ha := hstep_arith (typeRankBefore ty (ty ⟨k, hk⟩) k (Nat.le_of_succ_le hk))
                       (z 0 (ty ⟨k, hk⟩)) (z 1 (ty ⟨k, hk⟩)) (z 2 (ty ⟨k, hk⟩)) hlt_abc
          induction j using fin3_elim
          · exact ha.1
          · exact ha.2.1
          · exact ha.2.2
        · have hne : ty ⟨k, hk⟩ ≠ t := fun h => htt h.symm
          simp [hne, htt]
      rw [hstep 0, hstep 1, hstep 2]
      have hlast_eq : (⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩ : Fin m) = eLast := rfl
      rw [hlast_eq]
      by_cases hown : allocFromCounts ty z eLast = j
      · simp only [hown, and_true, ite_true]
        have htLast : ty eLast = 0 ∨ ty eLast = 1 ∨ ty eLast = 2 := by
          generalize ty eLast = x; induction x using fin3_elim <;> simp
        rcases htLast with ht | ht | ht
        · have htL : tLast = 0 := ht
          rw [htL, ht]
          simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
                     ite_true, ite_false, Nat.add_zero]
          simp only [nsmul]
          rw [add_assoc, add_comm (nsmul (ownedInPrefix k _ j 2) (col i 2)) (col i 0),
              ← add_assoc, add_assoc (nsmul (ownedInPrefix k _ j 0) (col i 0)),
              add_comm (nsmul (ownedInPrefix k _ j 1) (col i 1)) (col i 0),
              ← add_assoc]
        · have htL : tLast = 1 := ht
          rw [htL, ht]
          simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
                     ite_true, ite_false, Nat.add_zero]
          simp only [nsmul]
          rw [add_assoc, add_comm (nsmul (ownedInPrefix k _ j 2) (col i 2)) (col i 1),
              ← add_assoc, add_assoc (nsmul (ownedInPrefix k _ j 0) (col i 0))]
        · have htL : tLast = 2 := ht
          rw [htL, ht]
          simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
                     ite_true, ite_false, Nat.add_zero]
          simp only [nsmul, add_assoc]
      · simp only [hown, and_false, ite_false, Nat.add_zero, add_zero]
  have hfull := hprefix m (Nat.le_refl m)
  have hleft : bundleCost (fun a e => col a (ty e)) (allocFromCounts ty z) i j =
      finSum (fun e : Fin m => if allocFromCounts ty z ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_refl m)⟩ = j
                               then col i (ty ⟨e.val, Nat.lt_of_lt_of_le e.isLt (Nat.le_refl m)⟩) else 0) := by
    unfold bundleCost
    apply finSum_congr; intro e; rfl
  rw [hleft, hfull]
  have hown_m : ∀ t : Fin 3, ownedInPrefix m (Nat.le_refl m) j t = z j t := by
    intro t
    induction j using fin3_elim <;>
      (dsimp only [ownedInPrefix, startOf]; rw [typeRankBefore_eq_countType, ← hsum t]; omega)
  rw [hown_m 0, hown_m 1, hown_m 2]

/-- If `allocFromCounts ty z e = i`, then `z i (ty e) > 0`! -/
theorem allocFromCounts_pos {m : Nat} (ty : Fin m → Fin 3) (z : Fin 3 → Fin 3 → Nat)
    (hsum : ∀ t : Fin 3, z 0 t + z 1 t + z 2 t = countType ty t)
    (e : Fin m) (i : Fin 3) (he : allocFromCounts ty z e = i) :
    0 < z i (ty e) := by
  have hr : typeRankBefore ty (ty e) e.val (Nat.le_of_lt e.isLt) < countType ty (ty e) :=
    typeRankBefore_lt_countType ty e
  have htot := hsum (ty e)
  dsimp only [allocFromCounts] at he
  split at he
  · rename_i h0; subst he; omega
  · split at he
    · rename_i h0 h1; subst he; omega
    · rename_i h0 h1; subst he; omega

/-! ## Step 2: Turning a Valid Seed Allocation Certificate into Full `IsEFX0` -/

/-- Maps any multiplicity `k ≥ 1` to its class in `{1, 2, 3, 4, 5}`:
    `1 ↦ 1`, `2 ↦ 2`, `k ≥ 3 ↦ 3 + (k % 3)`. -/
def multClass (k : Nat) : Nat :=
  if k ≤ 2 then k else 3 + (k % 3)

theorem multClass_bounds {k : Nat} (hk : 1 ≤ k) : 1 ≤ multClass k ∧ multClass k ≤ 5 := by
  unfold multClass; split <;> omega

theorem multClass_pad {k s : Nat} (hk : 1 ≤ k) (hchk : checkSeedClass (multClass k) s = true) :
    s ≤ k ∧ (k - s) % 3 = 0 ∧ (3 ≤ k ↔ 3 ≤ multClass k) := by
  unfold checkSeedClass at hchk
  unfold multClass at hchk ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  by_cases hle : k ≤ 2
  · simp only [hle, ite_true] at hchk ⊢
    have hse : s = k := by
      rcases hchk.2 with hge3 | heq
      · omega
      · exact heq
    subst hse
    refine ⟨Nat.le_refl _, by omega, trivial⟩
  · simp only [hle, ite_false] at hchk ⊢
    have hle' : s ≤ 3 + k % 3 := hchk.1.1
    have hmod : (3 + k % 3 - s) % 3 = 0 := hchk.1.2
    refine ⟨by omega, by omega, ⟨fun _ => by omega, fun _ => by omega⟩⟩

/-- Relates `linForm` in agent `i`'s ordered basis `(o0, o1, o2)` back to `bundleCost i i - bundleCost i j - col i ch`. -/
theorem linForm_eq_bundle_diff {m : Nat}
    (col : Fin 3 → Fin 3 → R) (ty : Fin m → Fin 3)
    (sa : SeedAlloc) (pad : Fin 3 → Nat)
    (z : Fin 3 → Fin 3 → Nat)
    (hz : ∀ j t, z j t = getCount3 (getBundle sa j) t + pad t)
    (hsum : ∀ t, z 0 t + z 1 t + z 2 t = countType ty t)
    (profId : Nat) (i j ch : Fin 3) :
    let o := profOrder profId i.val
    let bi := getBundle sa i
    let bj := getBundle sa j
    let coef (t : Fin 3) : Int :=
      Int.ofNat (getCount3 bi t) - Int.ofNat (getCount3 bj t) - (if t == ch then 1 else 0)
    linForm (coef o.1) (coef o.2.1) (coef o.2.2) (col i o.1) (col i o.2.1) (col i o.2.2) =
      bundleCost (fun a e => col a (ty e)) (allocFromCounts ty z) i i -
      bundleCost (fun a e => col a (ty e)) (allocFromCounts ty z) i j -
      col i ch := by
  -- Both sides are sums over `t ∈ {0, 1, 2}` of `zsmul (coef t) (col i t)`!
  -- First prove the permutation-invariance of a 3-term sum `f o.1 + f o.2.1 + f o.2.2 = f 0 + f 1 + f 2`
  have hperm3 : ∀ (f : Fin 3 → R),
      let o := profOrder profId i.val
      f o.1 + f o.2.1 + f o.2.2 = f 0 + f 1 + f 2 := by
    intro f
    cases profId with
    | zero =>
      induction i using fin3_elim
      · rfl
      · change f 1 + f 0 + f 2 = f 0 + f 1 + f 2
        rw [add_comm (f 1) (f 0)]
      · change f 2 + f 0 + f 1 = f 0 + f 1 + f 2
        rw [add_comm (f 2) (f 0), add_assoc, add_comm (f 2) (f 1), ← add_assoc]
    | succ _ =>
      induction i using fin3_elim
      · rfl
      · change f 1 + f 2 + f 0 = f 0 + f 1 + f 2
        rw [add_assoc, add_comm (f 2) (f 0), ← add_assoc, add_comm (f 1) (f 0)]
      · change f 2 + f 0 + f 1 = f 0 + f 1 + f 2
        rw [add_comm (f 2) (f 0), add_assoc, add_comm (f 2) (f 1), ← add_assoc]
  dsimp only [linForm]
  rw [hperm3 (fun t => zsmul (Int.ofNat (getCount3 (getBundle sa i) t) -
                              Int.ofNat (getCount3 (getBundle sa j) t) -
                              (if t == ch then 1 else 0)) (col i t))]
  rw [bundleCost_allocFromCounts col ty z hsum i i,
      bundleCost_allocFromCounts col ty z hsum i j]
  -- Cancel `pad t` inside each term `t ∈ {0, 1, 2}`:
  have hterm : ∀ t : Fin 3,
      zsmul (Int.ofNat (getCount3 (getBundle sa i) t) -
             Int.ofNat (getCount3 (getBundle sa j) t) -
             (if t == ch then 1 else 0)) (col i t) =
      nsmul (z i t) (col i t) - nsmul (z j t) (col i t) - (if t == ch then col i t else 0) := by
    intro t
    rw [zsmul_sub_left, zsmul_sub_left, zsmul_ofNat, zsmul_ofNat]
    have hpad : nsmul (getCount3 (getBundle sa i) t) (col i t) -
                nsmul (getCount3 (getBundle sa j) t) (col i t) =
                nsmul (z i t) (col i t) - nsmul (z j t) (col i t) := by
      rw [hz i t, hz j t, add_nsmul, add_nsmul]
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
      calc
        nsmul (getCount3 (getBundle sa i) t) (col i t) + -(nsmul (getCount3 (getBundle sa j) t) (col i t))
            = nsmul (getCount3 (getBundle sa i) t) (col i t) +
              (nsmul (pad t) (col i t) + -(nsmul (pad t) (col i t))) +
              -(nsmul (getCount3 (getBundle sa j) t) (col i t)) := by
                rw [add_neg_cancel, add_zero]
        _ = (nsmul (getCount3 (getBundle sa i) t) (col i t) + nsmul (pad t) (col i t)) +
            (-(nsmul (getCount3 (getBundle sa j) t) (col i t)) + -(nsmul (pad t) (col i t))) := by
              rw [add_assoc, add_assoc, add_comm (-(nsmul (pad t) (col i t))) (-(nsmul (getCount3 (getBundle sa j) t) (col i t))),
                  ← add_assoc (nsmul (getCount3 (getBundle sa i) t) (col i t))]
    rw [hpad]
    congr 1
    by_cases htc : (t == ch) = true
    · simp [htc, zsmul, nsmul, zero_add]
    · simp [htc, zsmul, nsmul]
  rw [hterm 0, hterm 1, hterm 2]
  -- Sum the 3-term delta `(if 0 == ch then col i 0 else 0) + ... = col i ch`
  have hch_sum : (if (0 : Fin 3) == ch then col i 0 else 0) +
                 (if (1 : Fin 3) == ch then col i 1 else 0) +
                 (if (2 : Fin 3) == ch then col i 2 else 0) = col i ch := by
    match ch with
    | ⟨0, _⟩ => simp [add_zero]
    | ⟨1, _⟩ => simp [zero_add, add_zero]
    | ⟨2, _⟩ => simp [zero_add]
  -- Algebraic rearrangement of `(a0 - b0 - d0) + (a1 - b1 - d1) + (a2 - b2 - d2) = (a0+a1+a2) - (b0+b1+b2) - (d0+d1+d2)`
  have hrearr : ∀ a0 b0 d0 a1 b1 d1 a2 b2 d2 : R,
      (a0 - b0 - d0) + (a1 - b1 - d1) + (a2 - b2 - d2) =
      (a0 + a1 + a2) - (b0 + b1 + b2) - (d0 + d1 + d2) := by
    intro a0 b0 d0 a1 b1 d1 a2 b2 d2
    -- Helper: `(x - y) + (u - v) = (x + u) - (y + v)`
    have hsub2 : ∀ x y u v : R, (x - y) + (u - v) = (x + u) - (y + v) := by
      intro x y u v
      simp only [sub_eq_add_neg, neg_add]
      rw [add_assoc, ← add_assoc (-y) u (-v), add_comm (-y) u, add_assoc u (-y) (-v), ← add_assoc]
    rw [hsub2, hsub2, hsub2, hsub2]
  rw [hrearr, hch_sum]

/-- Canonical-profile completeness theorem: if all 3 types appear (`countType ty t ≥ 1`)
    and `col` obeys `profOrder profId` (`profId ∈ {0, 1}`), then complete `IsEFX0` exists! -/
theorem efx0_exists_canonical_profile {m : Nat}
    (col : Fin 3 → Fin 3 → R) (ty : Fin m → Fin 3)
    (hnn : ∀ i t, 0 ≤ col i t)
    (hpos : ∀ t : Fin 3, 1 ≤ countType ty t)
    (profId : Nat) (hpid : profId = 0 ∨ profId = 1)
    (hord : ∀ i : Fin 3,
      let o := profOrder profId i.val
      col i o.1 ≤ col i o.2.1 ∧ col i o.2.1 ≤ col i o.2.2) :
    ∃ alloc : Fin m → Fin 3, IsEFX0 (fun i e => col i (ty e)) alloc := by
  let c0 := multClass (countType ty 0)
  let c1 := multClass (countType ty 1)
  let c2 := multClass (countType ty 2)
  rcases exists_valid_seed_alloc profId c0 c1 c2 hpid
    (multClass_bounds (hpos 0)) (multClass_bounds (hpos 1)) (multClass_bounds (hpos 2))
    col hnn hord with ⟨cc, sa, hpid_eq, hc0_eq, hc1_eq, hc2_eq, hs0, hs1, hs2, hsums, hforms⟩
  have hp0 := multClass_pad (hpos 0) hs0
  have hp1 := multClass_pad (hpos 1) hs1
  have hp2 := multClass_pad (hpos 2) hs2
  let seedOf (t : Fin 3) : Nat :=
    match t with | ⟨0,_⟩ => cc.s0 | ⟨1,_⟩ => cc.s1 | ⟨2,_⟩ => cc.s2
  let padOf (t : Fin 3) : Nat := (countType ty t - seedOf t) / 3
  let z (j t : Fin 3) : Nat := getCount3 (getBundle sa j) t + padOf t
  have hsum_z : ∀ t : Fin 3, z 0 t + z 1 t + z 2 t = countType ty t := by
    unfold checkSeedAllocSums at hsums
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsums
    have h0 : sa.1.1 + sa.2.1.1 + sa.2.2.1 = cc.s0 := hsums.1.1
    have h1 : sa.1.2.1 + sa.2.1.2.1 + sa.2.2.2.1 = cc.s1 := hsums.1.2
    have h2 : sa.1.2.2 + sa.2.1.2.2 + sa.2.2.2.2 = cc.s2 := hsums.2
    intro t
    induction t using fin3_elim
    · change sa.1.1 + (countType ty 0 - cc.s0) / 3 +
             (sa.2.1.1 + (countType ty 0 - cc.s0) / 3) +
             (sa.2.2.1 + (countType ty 0 - cc.s0) / 3) = countType ty 0
      omega
    · change sa.1.2.1 + (countType ty 1 - cc.s1) / 3 +
             (sa.2.1.2.1 + (countType ty 1 - cc.s1) / 3) +
             (sa.2.2.2.1 + (countType ty 1 - cc.s1) / 3) = countType ty 1
      omega
    · change sa.1.2.2 + (countType ty 2 - cc.s2) / 3 +
             (sa.2.1.2.2 + (countType ty 2 - cc.s2) / 3) +
             (sa.2.2.2.2 + (countType ty 2 - cc.s2) / 3) = countType ty 2
      omega
  refine ⟨allocFromCounts ty z, fun i j e he => ?_⟩
  by_cases hij : i = j
  · subst hij
    exact bundleCost_sub_le (fun a x => col a (ty x)) (fun a x => hnn a (ty x)) _ i e
  · have hpos_z : 0 < z i (ty e) := allocFromCounts_pos ty z hsum_z e i he
    have ht_cases : ty e = 0 ∨ ty e = 1 ∨ ty e = 2 := by
      generalize ty e = x
      induction x using fin3_elim <;> simp
    -- Show `ty e` is in support `inSupport c0 c1 c2 (getBundle sa i) (ty e) = true`
    have hin : inSupport c0 c1 c2 (getBundle sa i) (ty e) = true := by
      unfold inSupport isPadded
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases ht_cases with ht | ht | ht
      · rw [ht] at hpos_z ⊢
        change 0 < getCount3 (getBundle sa i) 0 + (countType ty 0 - cc.s0) / 3 at hpos_z
        by_cases hgt : 0 < getCount3 (getBundle sa i) 0
        · exact Or.inr hgt
        · left
          have hdiv : 0 < (countType ty 0 - cc.s0) / 3 := by omega
          have hge3 : 3 ≤ countType ty 0 := by omega
          exact decide_eq_true_eq.mpr (hp0.2.2.mp hge3)
      · rw [ht] at hpos_z ⊢
        change 0 < getCount3 (getBundle sa i) 1 + (countType ty 1 - cc.s1) / 3 at hpos_z
        by_cases hgt : 0 < getCount3 (getBundle sa i) 1
        · exact Or.inr hgt
        · left
          have hdiv : 0 < (countType ty 1 - cc.s1) / 3 := by omega
          have hge3 : 3 ≤ countType ty 1 := by omega
          exact decide_eq_true_eq.mpr (hp1.2.2.mp hge3)
      · rw [ht] at hpos_z ⊢
        change 0 < getCount3 (getBundle sa i) 2 + (countType ty 2 - cc.s2) / 3 at hpos_z
        by_cases hgt : 0 < getCount3 (getBundle sa i) 2
        · exact Or.inr hgt
        · left
          have hdiv : 0 < (countType ty 2 - cc.s2) / 3 := by omega
          have hge3 : 3 ≤ countType ty 2 := by omega
          exact decide_eq_true_eq.mpr (hp2.2.2.mp hge3)
    -- Extract `ch` = cheapestInOrder and prove `col i ch ≤ col i (ty e)`!
    let o := profOrder profId i.val
    have hch_ex : ∃ ch : Fin 3, cheapestInOrder c0 c1 c2 (getBundle sa i) o = some ch ∧
        col i ch ≤ col i (ty e) := by
      have ho := hord i
      have hcov_o : ty e = o.1 ∨ ty e = o.2.1 ∨ ty e = o.2.2 := by
        dsimp only [o]
        cases profId with
        | zero =>
          rcases ht_cases with ht | ht | ht <;> rw [ht] <;>
            (induction i using fin3_elim <;> simp [profOrder])
        | succ _ =>
          rcases ht_cases with ht | ht | ht <;> rw [ht] <;>
            (induction i using fin3_elim <;> simp [profOrder])
      unfold cheapestInOrder
      by_cases h1 : inSupport c0 c1 c2 (getBundle sa i) o.1 = true
      · simp only [h1, ite_true]
        refine ⟨o.1, rfl, ?_⟩
        rcases hcov_o with h | h | h
        · rw [h]; exact le_refl _
        · rw [h]; exact ho.1
        · rw [h]; exact le_trans ho.1 ho.2
      · simp only [h1]
        by_cases h2 : inSupport c0 c1 c2 (getBundle sa i) o.2.1 = true
        · simp only [h2, ite_true]
          refine ⟨o.2.1, rfl, ?_⟩
          rcases hcov_o with h | h | h
          · rw [h] at hin; exact absurd hin h1
          · rw [h]; exact le_refl _
          · rw [h]; exact ho.2
        · simp only [h2]
          have h3 : inSupport c0 c1 c2 (getBundle sa i) o.2.2 = true := by
            rcases hcov_o with h | h | h
            · rw [h] at hin; exact absurd hin h1
            · rw [h] at hin; exact absurd hin h2
            · rwa [← h]
          simp only [h3, ite_true]
          refine ⟨o.2.2, rfl, ?_⟩
          rcases hcov_o with h | h | h
          · rw [h] at hin; exact absurd hin h1
          · rw [h] at hin; exact absurd hin h2
          · rw [h]; exact le_refl _
    rcases hch_ex with ⟨ch, hch, hch_le⟩
    -- Apply `hforms i` to the `j`-th form!
    let bi := getBundle sa i
    let bj := getBundle sa j
    let coef (t : Fin 3) : Int :=
      Int.ofNat (getCount3 bi t) - Int.ofNat (getCount3 bj t) - (if t == ch then 1 else 0)
    let fm : Int × Int × Int := (coef o.1, coef o.2.1, coef o.2.2)
    have hfm_mem : fm ∈ efxFormsFor profId c0 c1 c2 sa i := by
      unfold efxFormsFor
      dsimp only [o] at hch ⊢
      rw [hch]
      simp only [List.mem_map, List.mem_filter]
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · match j with
        | ⟨0, _⟩ => simp
        | ⟨1, _⟩ => simp
        | ⟨2, _⟩ => simp
      · simp [bne_iff_ne, Ne.symm hij]
    have hlin := hforms i fm hfm_mem
    have heq_diff := linForm_eq_bundle_diff col ty sa padOf z (fun a t => rfl) hsum_z profId i j ch
    dsimp only [fm, coef, bi, bj, o] at hlin heq_diff
    rw [heq_diff] at hlin
    -- From `bundleCost i i - bundleCost i j - col i ch ≤ 0` and `col i ch ≤ col i (ty e)`,
    -- conclude `bundleCost i i - col i (ty e) ≤ bundleCost i j`!
    have h1 : bundleCost (fun a x => col a (ty x)) (allocFromCounts ty z) i i - col i ch ≤
              bundleCost (fun a x => col a (ty x)) (allocFromCounts ty z) i j := by
      have h2 := le_of_sub_nonpos hlin
      -- h2 : bundleCost i i - bundleCost i j ≤ col i ch
      have h3 := add_le_add_right h2 (bundleCost (fun a x => col a (ty x)) (allocFromCounts ty z) i j - col i ch)
      -- Simplify cleanly via sub_eq_add_neg
      apply le_of_sub_nonpos
      have hswap : (bundleCost (fun a x => col a (ty x)) (allocFromCounts ty z) i i - col i ch) -
                   bundleCost (fun a x => col a (ty x)) (allocFromCounts ty z) i j =
                   bundleCost (fun a x => col a (ty x)) (allocFromCounts ty z) i i -
                   bundleCost (fun a x => col a (ty x)) (allocFromCounts ty z) i j - col i ch := by
        simp only [sub_eq_add_neg, add_assoc]
        rw [add_comm (-col i ch)]
      rw [hswap]
      exact hlin
    exact le_trans (sub_le_sub (le_refl _) hch_le) h1

/-! ## Step 3: Sorting, Relabeling, and Complete Induction for Theorem 1 -/

/-- Sorting 3 elements `(a, b, c) : R` gives a permutation of `Fin 3` in increasing order. -/
theorem exists_sort3 (f : Fin 3 → R) :
    ∃ (p : Fin 3 × Fin 3 × Fin 3),
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      f p.1 ≤ f p.2.1 ∧ f p.2.1 ≤ f p.2.2 := by
  cases le_total (f 0) (f 1) with
  | inl h01 =>
    cases le_total (f 1) (f 2) with
    | inl h12 => exact ⟨(0, 1, 2), by decide, by decide, by decide, h01, h12⟩
    | inr h21 =>
      cases le_total (f 0) (f 2) with
      | inl h02 => exact ⟨(0, 2, 1), by decide, by decide, by decide, h02, h21⟩
      | inr h20 => exact ⟨(2, 0, 1), by decide, by decide, by decide, h20, h01⟩
  | inr h10 =>
    cases le_total (f 0) (f 2) with
    | inl h02 => exact ⟨(1, 0, 2), by decide, by decide, by decide, h10, h02⟩
    | inr h20 =>
      cases le_total (f 1) (f 2) with
      | inl h12 => exact ⟨(1, 2, 0), by decide, by decide, by decide, h12, h20⟩
      | inr h21 => exact ⟨(2, 1, 0), by decide, by decide, by decide, h21, h10⟩

/-- Transporting `IsEFX0` across an agent permutation `ap` (with inverse `aq`). -/
theorem efx0_transport_agents {m : Nat}
    (cost : Fin 3 → Fin m → R) (ap aq : Fin 3 → Fin 3)
    (haq : ∀ x, aq (ap x) = x) (hap : ∀ x, ap (aq x) = x)
    (alloc' : Fin m → Fin 3)
    (hefx : IsEFX0 (fun i e => cost (ap i) e) alloc') :
    IsEFX0 cost (fun e => ap (alloc' e)) := by
  intro i j e he
  have he' : alloc' e = aq i := by have h := congrArg aq he; rwa [haq] at h
  have hbc : ∀ a b : Fin 3,
      bundleCost cost (fun x => ap (alloc' x)) a b =
      bundleCost (fun r x => cost (ap r) x) alloc' (aq a) (aq b) := by
    intro a b
    unfold bundleCost
    apply finSum_congr
    intro x
    dsimp only
    rw [hap a]
    have hiff : (ap (alloc' x) = b) ↔ (alloc' x = aq b) :=
      ⟨fun h => by rw [← haq (alloc' x), h], fun h => by rw [h, hap]⟩
    by_cases h : alloc' x = aq b
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  rw [hbc i i, hbc i j]
  have hci : cost i e = cost (ap (aq i)) e := by rw [hap i]
  rw [hci]
  exact hefx (aq i) (aq j) e he'

/-- **MAIN THEOREM 1 (Complete Exact 3-Chore-Type Dichotomy — $n = 3$ Existence for ALL $m$):**
    For EVERY linearly ordered commutative ring `R` (including `Int`, `Rat`, and `Real`),
    EVERY number of chores `m : Nat`, and EVERY nonnegative additive cost matrix
    `cost : Fin 3 → Fin m → R` with at most 3 distinct chore types,
    there exists a complete strong `EFX_0` allocation! -/
theorem three_agents_three_chore_types_efx0
    {m : Nat} (cost : Fin 3 → Fin m → R)
    (h3 : HasAtMostThreeTypes cost) :
    ∃ alloc : Fin m → Fin 3, IsEFX0 cost alloc := by
  induction m with
  | zero =>
    refine ⟨fun e => Fin.elim0 e, fun _ _ e => Fin.elim0 e⟩
  | succ m ih =>
    rcases h3 with ⟨col, ty, hnn_col, hcost⟩
    have hnn : ∀ i e, 0 ≤ cost i e := fun i e => by rw [hcost i e]; exact hnn_col i (ty e)
    -- Helper: if some item `eStar` is weakly cheapest for two distinct agents `u ≠ v`,
    -- apply `shared_cheapest_insertion_any` + IH!
    have handle_shared : ∀ (u v : Fin 3) (eStar : Fin (m + 1)), u ≠ v →
        (∀ e, cost u eStar ≤ cost u e) → (∀ e, cost v eStar ≤ cost v e) →
        ∃ alloc : Fin (m + 1) → Fin 3, IsEFX0 cost alloc := by
      intro u v eStar huv hmu hmv
      apply shared_cheapest_insertion_any cost hnn u v huv eStar hmu hmv
      apply ih
      exact ⟨col, fun e => ty (if e.val < eStar.val then e.castSucc else e.succ),
             hnn_col, fun i e => hcost i _⟩
    -- Check if every type `t ∈ {0, 1, 2}` has at least one copy (`countType ty t ≥ 1`).
    -- Helper: `1 ≤ countType ty t → ∃ e, ty e = t`.
    have exists_of_count_pos : ∀ t : Fin 3, 1 ≤ countType ty t → ∃ e : Fin (m + 1), ty e = t := by
      intro t hpos
      apply Classical.byContradiction
      intro hno
      have hzero : ∀ (k : Nat) (hk : k ≤ m + 1), countType.go ty t k hk = 0 := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [countType.go, ihk (Nat.le_of_succ_le hk)]
          have hne : ty ⟨k, hk⟩ ≠ t := fun h => hno ⟨⟨k, hk⟩, h⟩
          simp [hne]
      have hz := hzero (m + 1) (Nat.le_refl _)
      unfold countType at hpos
      omega
    -- If ANY type has count 0, then all `m + 1` chores use at most 2 types, so by pigeonhole
    -- two of the 3 agents share a weakly cheapest present chore!
    by_cases hall_pos : 1 ≤ countType ty 0 ∧ 1 ≤ countType ty 1 ∧ 1 ≤ countType ty 2
    · -- All 3 types are present! Find sorted type orderings for agents 0, 1, 2.
      rcases exists_sort3 (col 0) with ⟨p0, hp0_01, hp0_02, hp0_12, ho0_1, ho0_2⟩
      rcases exists_sort3 (col 1) with ⟨p1, hp1_01, hp1_02, hp1_12, ho1_1, ho1_2⟩
      rcases exists_sort3 (col 2) with ⟨p2, hp2_01, hp2_02, hp2_12, ho2_1, ho2_2⟩
      have hmin_of_sort : ∀ (i : Fin 3) (p : Fin 3 × Fin 3 × Fin 3),
          p.1 ≠ p.2.1 → p.1 ≠ p.2.2 → p.2.1 ≠ p.2.2 →
          col i p.1 ≤ col i p.2.1 → col i p.2.1 ≤ col i p.2.2 →
          ∀ t : Fin 3, col i p.1 ≤ col i t := by
        intro i p h01 h02 h12 h1 h2 t
        have hcov : t = p.1 ∨ t = p.2.1 ∨ t = p.2.2 := by
          rcases p with ⟨a, b, c⟩
          induction a using fin3_elim <;> induction b using fin3_elim <;>
            induction c using fin3_elim <;> induction t using fin3_elim <;>
            (first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | simp)
        rcases hcov with rfl | rfl | rfl
        · exact le_refl _
        · exact h1
        · exact le_trans h1 h2
      -- If any two agents share their cheapest type (`p0.1 = p1.1`, `p0.1 = p2.1`, or `p1.1 = p2.1`),
      -- pick an item of that type and apply `handle_shared`!
      have hpos_t : ∀ t : Fin 3, 1 ≤ countType ty t := by
        intro t; match t with
        | ⟨0,_⟩ => exact hall_pos.1
        | ⟨1,_⟩ => exact hall_pos.2.1
        | ⟨2,_⟩ => exact hall_pos.2.2
      by_cases h01_eq : p0.1 = p1.1
      · rcases exists_of_count_pos p0.1 (hpos_t p0.1) with ⟨eStar, heStar⟩
        exact handle_shared 0 1 eStar (by decide)
          (fun e => by rw [hcost 0 eStar, hcost 0 e, heStar]; exact hmin_of_sort 0 p0 hp0_01 hp0_02 hp0_12 ho0_1 ho0_2 (ty e))
          (fun e => by rw [hcost 1 eStar, hcost 1 e, heStar, h01_eq]; exact hmin_of_sort 1 p1 hp1_01 hp1_02 hp1_12 ho1_1 ho1_2 (ty e))
      by_cases h02_eq : p0.1 = p2.1
      · rcases exists_of_count_pos p0.1 (hpos_t p0.1) with ⟨eStar, heStar⟩
        exact handle_shared 0 2 eStar (by decide)
          (fun e => by rw [hcost 0 eStar, hcost 0 e, heStar]; exact hmin_of_sort 0 p0 hp0_01 hp0_02 hp0_12 ho0_1 ho0_2 (ty e))
          (fun e => by rw [hcost 2 eStar, hcost 2 e, heStar, h02_eq]; exact hmin_of_sort 2 p2 hp2_01 hp2_02 hp2_12 ho2_1 ho2_2 (ty e))
      by_cases h12_eq : p1.1 = p2.1
      · rcases exists_of_count_pos p1.1 (hpos_t p1.1) with ⟨eStar, heStar⟩
        exact handle_shared 1 2 eStar (by decide)
          (fun e => by rw [hcost 1 eStar, hcost 1 e, heStar]; exact hmin_of_sort 1 p1 hp1_01 hp1_02 hp1_12 ho1_1 ho1_2 (ty e))
          (fun e => by rw [hcost 2 eStar, hcost 2 e, heStar, h12_eq]; exact hmin_of_sort 2 p2 hp2_01 hp2_02 hp2_12 ho2_1 ho2_2 (ty e))
      -- Now all 3 cheapest types `p0.1, p1.1, p2.1` are pairwise distinct!
      -- Relabel types by `tp : Fin 3 → Fin 3` with `tp 0 = p0.1, tp 1 = p1.1, tp 2 = p2.1`,
      -- then relabel simultaneously by an agent/type bijection `(ap, aq)` into canonical `profId ∈ {0, 1}`!
      let tp : Fin 3 → Fin 3 := fun t => match t with | ⟨0,_⟩ => p0.1 | ⟨1,_⟩ => p1.1 | ⟨2,_⟩ => p2.1
      -- Build inverse `tq` of `tp`
      have htp_bij : ∃ tq : Fin 3 → Fin 3, (∀ t, tq (tp t) = t) ∧ (∀ t, tp (tq t) = t) := by
        let tq : Fin 3 → Fin 3 := fun x => if x = p0.1 then 0 else if x = p1.1 then 1 else 2
        refine ⟨tq, ?_, ?_⟩
        · intro t
          dsimp only [tp, tq]
          match t with
          | ⟨0,_⟩ => simp
          | ⟨1,_⟩ => simp [Ne.symm h01_eq]
          | ⟨2,_⟩ => simp [Ne.symm h02_eq, Ne.symm h12_eq]
        · intro x
          dsimp only [tp, tq]
          by_cases hx0 : x = p0.1
          · rw [ite_eq_left hx0]; exact hx0.symm
          · rw [ite_eq_right hx0]
            by_cases hx1 : x = p1.1
            · rw [ite_eq_left hx1]; exact hx1.symm
            · rw [ite_eq_right hx1]
              change p2.1 = x
              generalize p0.1 = a at hx0 h01_eq h02_eq
              generalize p1.1 = b at hx1 h01_eq h12_eq
              generalize p2.1 = c at h02_eq h12_eq ⊢
              induction a using fin3_elim <;> induction b using fin3_elim <;>
                induction c using fin3_elim <;> induction x using fin3_elim <;>
                (first | rfl | exact absurd rfl hx0 | exact absurd rfl hx1 |
                         exact absurd rfl h01_eq | exact absurd rfl h02_eq | exact absurd rfl h12_eq)
      rcases htp_bij with ⟨tq, htq_tp, htp_tq⟩
      let col1 : Fin 3 → Fin 3 → R := fun i t => col i (tp t)
      let ty1 : Fin (m + 1) → Fin 3 := fun e => tq (ty e)
      have hcol1_min : ∀ i t : Fin 3, col1 i i ≤ col1 i t := by
        intro i t
        dsimp only [col1, tp]
        match i with
        | ⟨0,_⟩ => exact hmin_of_sort 0 p0 hp0_01 hp0_02 hp0_12 ho0_1 ho0_2 (tp t)
        | ⟨1,_⟩ => exact hmin_of_sort 1 p1 hp1_01 hp1_02 hp1_12 ho1_1 ho1_2 (tp t)
        | ⟨2,_⟩ => exact hmin_of_sort 2 p2 hp2_01 hp2_02 hp2_12 ho2_1 ho2_2 (tp t)
      have hty1_pos : ∀ t : Fin 3, 1 ≤ countType ty1 t := by
        intro t
        have hct_eq : countType ty1 t = countType ty (tp t) := by
          unfold countType
          have hgo : ∀ (k : Nat) (hk : k ≤ m + 1),
              countType.go ty1 t k hk = countType.go ty (tp t) k hk := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k ihk =>
              simp only [countType.go, ihk (Nat.le_of_succ_le hk)]
              have hiff : (ty1 ⟨k, hk⟩ = t) ↔ (ty ⟨k, hk⟩ = tp t) :=
                ⟨fun h => by dsimp only [ty1] at h; rw [← htp_tq (ty ⟨k, hk⟩), h],
                 fun h => by dsimp only [ty1]; rw [h, htq_tp]⟩
              by_cases h : ty ⟨k, hk⟩ = tp t
              · simp [h, hiff.mpr h]
              · simp [h, mt hiff.mp h]
          exact hgo (m + 1) (Nat.le_refl _)
        rw [hct_eq]
        exact hpos_t (tp t)
      -- Helper: apply canonical solver after simultaneous agent+type permutation `ap` (with inverse `aq`)!
      have solve_by_sym : ∀ (profId : Nat) (hpid : profId = 0 ∨ profId = 1)
          (ap aq : Fin 3 → Fin 3), (∀ x, aq (ap x) = x) → (∀ x, ap (aq x) = x) →
          (∀ i : Fin 3,
            let o := profOrder profId i.val
            col1 (ap i) (ap o.1) ≤ col1 (ap i) (ap o.2.1) ∧
            col1 (ap i) (ap o.2.1) ≤ col1 (ap i) (ap o.2.2)) →
          ∃ alloc : Fin (m + 1) → Fin 3, IsEFX0 cost alloc := by
        intro profId hpid ap aq haq hap hord_sym
        let col2 : Fin 3 → Fin 3 → R := fun i t => col1 (ap i) (ap t)
        let ty2 : Fin (m + 1) → Fin 3 := fun e => aq (ty1 e)
        have hnn2 : ∀ i t, 0 ≤ col2 i t := fun i t => hnn_col (ap i) (tp (ap t))
        have hpos2 : ∀ t, 1 ≤ countType ty2 t := by
          intro t
          have hct_eq : countType ty2 t = countType ty1 (ap t) := by
            unfold countType
            have hgo : ∀ (k : Nat) (hk : k ≤ m + 1),
                countType.go ty2 t k hk = countType.go ty1 (ap t) k hk := by
              intro k hk
              induction k with
              | zero => rfl
              | succ k ihk =>
                simp only [countType.go, ihk (Nat.le_of_succ_le hk)]
                have hiff : (ty2 ⟨k, hk⟩ = t) ↔ (ty1 ⟨k, hk⟩ = ap t) :=
                  ⟨fun h => by dsimp only [ty2] at h; rw [← hap (ty1 ⟨k, hk⟩), h],
                   fun h => by dsimp only [ty2]; rw [h, haq]⟩
                by_cases h : ty1 ⟨k, hk⟩ = ap t
                · simp [h, hiff.mpr h]
                · simp [h, mt hiff.mp h]
            exact hgo (m + 1) (Nat.le_refl _)
          rw [hct_eq]; exact hty1_pos (ap t)
        rcases efx0_exists_canonical_profile col2 ty2 hnn2 hpos2 profId hpid hord_sym with ⟨alloc2, halloc2⟩
        have hcost_eq : (fun i e => col2 i (ty2 e)) = (fun i e => cost (ap i) e) := by
          funext i e
          dsimp only [col2, ty2, col1, ty1]
          rw [hap (tq (ty e)), htp_tq (ty e), hcost (ap i) e]
        rw [hcost_eq] at halloc2
        exact ⟨fun e => ap (alloc2 e), efx0_transport_agents cost ap aq haq hap alloc2 halloc2⟩
      -- Now dispatch all 8 order combinations of `(col1 0 1 ? col1 0 2)`, `(col1 1 2 ? col1 1 0)`, `(col1 2 0 ? col1 2 1)`!
      let id3 : Fin 3 → Fin 3 := fun x => x
      let rot1 : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0
      let rot2 : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 2 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 1
      let sw01 : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 2
      let sw02 : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 2 | ⟨1,_⟩ => 1 | ⟨2,_⟩ => 0
      let sw12 : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 0 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 1
      cases le_total (col1 0 1) (col1 0 2) with
      | inl c0_12 =>
        cases le_total (col1 1 2) (col1 1 0) with
        | inl c1_20 =>
          cases le_total (col1 2 0) (col1 2 1) with
          | inl c2_01 =>
            -- (0<1<2, 1<2<0, 2<0<1) -> profId = 1, identity!
            exact solve_by_sym 1 (Or.inr rfl) id3 id3 (fun _ => rfl) (fun _ => rfl) (fun i => by
              match i with
              | ⟨0,_⟩ => exact ⟨hcol1_min 0 1, c0_12⟩
              | ⟨1,_⟩ => exact ⟨hcol1_min 1 2, c1_20⟩
              | ⟨2,_⟩ => exact ⟨hcol1_min 2 0, c2_01⟩)
          | inr c2_10 =>
            -- (0<1<2, 1<2<0, 2<1<0) -> profId = 0 via `rot1` (0↦1: 1<2<0; 1↦2: 2<1<0; 2↦0: 0<1<2)!
            exact solve_by_sym 0 (Or.inl rfl) rot1 rot2
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun i => by
                match i with
                | ⟨0,_⟩ => exact ⟨hcol1_min 1 2, c1_20⟩
                | ⟨1,_⟩ => exact ⟨hcol1_min 2 1, c2_10⟩
                | ⟨2,_⟩ => exact ⟨hcol1_min 0 1, c0_12⟩)
        | inr c1_02 =>
          cases le_total (col1 2 0) (col1 2 1) with
          | inl c2_01 =>
            -- (0<1<2, 1<0<2, 2<0<1) -> profId = 0, identity!
            exact solve_by_sym 0 (Or.inl rfl) id3 id3 (fun _ => rfl) (fun _ => rfl) (fun i => by
              match i with
              | ⟨0,_⟩ => exact ⟨hcol1_min 0 1, c0_12⟩
              | ⟨1,_⟩ => exact ⟨hcol1_min 1 0, c1_02⟩
              | ⟨2,_⟩ => exact ⟨hcol1_min 2 0, c2_01⟩)
          | inr c2_10 =>
            -- (0<1<2, 1<0<2, 2<1<0) -> profId = 0 via `sw02` (0↦2: 2<1<0; 1↦1: 1<0<2? Wait: profId=0 needs 0:(0<1<2)->2:(2<1<0), 1:(1<0<2)->1:(1<2<0)? Use `sw01`!
            -- Check `sw01` (0↔1, 2 fixed):
            --   i=0: col1 1 (1, 0, 2) -> 1<0<2 ✓
            --   i=1: col1 0 (0, 1, 2) -> 0<1<2 ✓
            --   i=2: col1 2 (2, 1, 0) -> 2<1<0 ✓  -- YES! `sw01` maps to `profId = 0`!
            exact solve_by_sym 0 (Or.inl rfl) sw01 sw01
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun i => by
                match i with
                | ⟨0,_⟩ => exact ⟨hcol1_min 1 0, c1_02⟩
                | ⟨1,_⟩ => exact ⟨hcol1_min 0 1, c0_12⟩
                | ⟨2,_⟩ => exact ⟨hcol1_min 2 1, c2_10⟩)
      | inr c0_21 =>
        cases le_total (col1 1 2) (col1 1 0) with
        | inl c1_20 =>
          cases le_total (col1 2 0) (col1 2 1) with
          | inl c2_01 =>
            -- (0<2<1, 1<2<0, 2<0<1) -> profId = 0 via `rot2` (0↦2: 2<0<1; 1↦0: 0<2<1; 2↦1: 1<2<0)!
            exact solve_by_sym 0 (Or.inl rfl) rot2 rot1
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun i => by
                match i with
                | ⟨0,_⟩ => exact ⟨hcol1_min 2 0, c2_01⟩
                | ⟨1,_⟩ => exact ⟨hcol1_min 0 2, c0_21⟩
                | ⟨2,_⟩ => exact ⟨hcol1_min 1 2, c1_20⟩)
          | inr c2_10 =>
            -- (0<2<1, 1<2<0, 2<1<0) -> profId = 0 via `sw02` (0↦2: 2<1<0; 1↦1: 1<2<0; 2↦0: 0<2<1)!
            exact solve_by_sym 0 (Or.inl rfl) sw02 sw02
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun i => by
                match i with
                | ⟨0,_⟩ => exact ⟨hcol1_min 2 1, c2_10⟩
                | ⟨1,_⟩ => exact ⟨hcol1_min 1 2, c1_20⟩
                | ⟨2,_⟩ => exact ⟨hcol1_min 0 2, c0_21⟩)
        | inr c1_02 =>
          cases le_total (col1 2 0) (col1 2 1) with
          | inl c2_01 =>
            -- (0<2<1, 1<0<2, 2<0<1) -> profId = 0 via `sw12` (0↦0: 0<2<1; 1↦2: 2<0<1; 2↦1: 1<0<2)!
            exact solve_by_sym 0 (Or.inl rfl) sw12 sw12
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun i => by
                match i with
                | ⟨0,_⟩ => exact ⟨hcol1_min 0 2, c0_21⟩
                | ⟨1,_⟩ => exact ⟨hcol1_min 2 0, c2_01⟩
                | ⟨2,_⟩ => exact ⟨hcol1_min 1 0, c1_02⟩)
          | inr c2_10 =>
            -- (0<2<1, 1<0<2, 2<1<0) -> profId = 1 via `sw12` (0↦0: 0<2<1; 1↦2: 2<1<0; 2↦1: 1<0<2)!
            exact solve_by_sym 1 (Or.inr rfl) sw12 sw12
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun x => by match x with | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl)
              (fun i => by
                match i with
                | ⟨0,_⟩ => exact ⟨hcol1_min 0 2, c0_21⟩
                | ⟨1,_⟩ => exact ⟨hcol1_min 2 1, c2_10⟩
                | ⟨2,_⟩ => exact ⟨hcol1_min 1 0, c1_02⟩)
    · -- At least one type `t_miss` has `countType ty t_miss = 0`!
      -- Hence every present item `e` has `ty e ≠ t_miss` (at most 2 types present).
      -- Each of the 3 agents attains a minimum over `Fin (m + 1)` at some item `e_i` of type `ty e_i ≠ t_miss`.
      -- By pigeonhole on 2 remaining types among 3 agents, two agents `u ≠ v` share a cheapest present type!
      have hmiss : ∃ tMiss : Fin 3, ∀ e : Fin (m + 1), ty e ≠ tMiss := by
        have hzero_no_elem : ∀ t : Fin 3, ¬ (1 ≤ countType ty t) → ∀ e : Fin (m + 1), ty e ≠ t := by
          intro t hnot e he
          have hlt := typeRankBefore_lt_countType ty e
          rw [he] at hlt
          omega
        by_cases h0 : 1 ≤ countType ty 0
        · by_cases h1 : 1 ≤ countType ty 1
          · exact ⟨2, hzero_no_elem 2 (fun h2 => hall_pos ⟨h0, h1, h2⟩)⟩
          · exact ⟨1, hzero_no_elem 1 h1⟩
        · exact ⟨0, hzero_no_elem 0 h0⟩
      rcases hmiss with ⟨tMiss, hne_miss⟩
      rcases exists_min_fin (cost 0) with ⟨e0, he0⟩
      rcases exists_min_fin (cost 1) with ⟨e1, he1⟩
      rcases exists_min_fin (cost 2) with ⟨e2, he2⟩
      -- If `ty e_u = ty e_v`, then `cost v e_u = cost v e_v ≤ cost v e` for all `e`!
      have same_ty : ∀ (u v : Fin 3) (eu ev : Fin (m + 1)), u ≠ v →
          ty eu = ty ev → (∀ e, cost u eu ≤ cost u e) → (∀ e, cost v ev ≤ cost v e) →
          ∃ alloc : Fin (m + 1) → Fin 3, IsEFX0 cost alloc := by
        intro u v eu ev huv hty hu hv
        refine handle_shared u v eu huv hu (fun e => ?_)
        rw [hcost v eu, hty, ← hcost v ev]
        exact hv e
      by_cases h01 : ty e0 = ty e1
      · exact same_ty 0 1 e0 e1 (by decide) h01 he0 he1
      by_cases h02 : ty e0 = ty e2
      · exact same_ty 0 2 e0 e2 (by decide) h02 he0 he2
      by_cases h12 : ty e1 = ty e2
      · exact same_ty 1 2 e1 e2 (by decide) h12 he1 he2
      -- Contradiction: 3 distinct types `ty e0, ty e1, ty e2` all `≠ tMiss` in `Fin 3`!
      exfalso
      have hn0 := hne_miss e0
      have hn1 := hne_miss e1
      have hn2 := hne_miss e2
      generalize ty e0 = a at hn0 h01 h02
      generalize ty e1 = b at hn1 h01 h12
      generalize ty e2 = c at hn2 h02 h12
      induction tMiss using fin3_elim <;> induction a using fin3_elim <;>
        induction b using fin3_elim <;> induction c using fin3_elim <;>
        (first | exact hn0 rfl | exact hn1 rfl | exact hn2 rfl |
                 exact h01 rfl | exact h02 rfl | exact h12 rfl)

end MainProof

/-! ## Axiom Audit (MUST show ONLY standard core axioms; ZERO `sorryAx`, ZERO `ofReduceBool`!) -/

#print axioms three_agents_three_chore_types_efx0
#print axioms four_types_efx0_exists
#print axioms four_types_unbounded_imbalance

end ThreeTypeChoresEFX
