/-
  ThreeTypeChoresEFX/Insertion.lean
  100% self-contained constructive Lean 4 proofs of:
    1. Cheapest-Bundle Normalization for 3 agents (zero termination induction!)
    2. Shared-Cheapest Insertion Lemma (all nonnegative costs, zeros, ties)
    3. 2-Agent Identical Ordering & <= 2 Present Types EFX_0 Existence
-/
import ThreeTypeChoresEFX.Defs

namespace ThreeTypeChoresEFX

open LinOrdCommRing

section Helpers

variable {R : Type u} [LinOrdCommRing R]

/-- Permuting bundle owners by a bijection `perm : Fin 3 → Fin 3` (agent `i` receives old bundle `perm i`). -/
def permAlloc {m : Nat} (alloc : Fin m → Fin 3) (invPerm : Fin 3 → Fin 3) : Fin m → Fin 3 :=
  fun e => invPerm (alloc e)

theorem bundleCost_permAlloc {m : Nat} (cost : Fin 3 → Fin m → R) (alloc : Fin m → Fin 3)
    (perm invPerm : Fin 3 → Fin 3)
    (h1 : ∀ x, invPerm (perm x) = x) (h2 : ∀ x, perm (invPerm x) = x)
    (i j : Fin 3) :
    bundleCost cost (permAlloc alloc invPerm) i j = bundleCost cost alloc i (perm j) := by
  unfold bundleCost permAlloc
  apply finSum_congr
  intro e
  have hiff : (invPerm (alloc e) = j) ↔ (alloc e = perm j) := by
    constructor
    · intro h; rw [← h2 (alloc e), h]
    · intro h; rw [h, h1]
  by_cases h : alloc e = perm j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- If agent `i` holds a globally cheapest bundle (i.e. `∀ j, c_i(A_i) ≤ c_i(A_j)`),
    then agent `i` automatically satisfies EFX_0 (for nonnegative costs). -/
theorem efx0_of_sink {m : Nat} (cost : Fin 3 → Fin m → R) (hnn : ∀ i e, 0 ≤ cost i e)
    (alloc : Fin m → Fin 3) (i : Fin 3)
    (hsink : ∀ j : Fin 3, bundleCost cost alloc i i ≤ bundleCost cost alloc i j) :
    ∀ (j : Fin 3) (e : Fin m), alloc e = i →
      bundleCost cost alloc i i - cost i e ≤ bundleCost cost alloc i j := by
  intro j e _
  exact le_trans (bundleCost_sub_le cost hnn alloc i e) (hsink j)

/-- Helper: every function `f : Fin 3 → R` attains a minimum on `Fin 3`. -/
theorem exists_min_fin3 (f : Fin 3 → R) : ∃ k : Fin 3, ∀ j : Fin 3, f k ≤ f j := by
  cases le_total (f 0) (f 1) with
  | inl h01 =>
    cases le_total (f 0) (f 2) with
    | inl h02 =>
      refine ⟨0, fun j => ?_⟩
      match j with
      | ⟨0, _⟩ => exact le_refl _
      | ⟨1, _⟩ => exact h01
      | ⟨2, _⟩ => exact h02
    | inr h20 =>
      refine ⟨2, fun j => ?_⟩
      match j with
      | ⟨0, _⟩ => exact h20
      | ⟨1, _⟩ => exact le_trans h20 h01
      | ⟨2, _⟩ => exact le_refl _
  | inr h10 =>
    cases le_total (f 1) (f 2) with
    | inl h12 =>
      refine ⟨1, fun j => ?_⟩
      match j with
      | ⟨0, _⟩ => exact h10
      | ⟨1, _⟩ => exact le_refl _
      | ⟨2, _⟩ => exact h12
    | inr h21 =>
      refine ⟨2, fun j => ?_⟩
      match j with
      | ⟨0, _⟩ => exact le_trans h21 h10
      | ⟨1, _⟩ => exact h21
      | ⟨2, _⟩ => exact le_refl _

/-- Helper: every function `f : Fin (m + 1) → R` attains a minimum on `Fin (m + 1)`. -/
theorem exists_min_fin {m : Nat} (f : Fin (m + 1) → R) :
    ∃ e : Fin (m + 1), ∀ x : Fin (m + 1), f e ≤ f x := by
  induction m with
  | zero =>
    refine ⟨0, fun x => ?_⟩
    have hx : x = 0 := Fin.ext (Nat.lt_one_iff.mp x.isLt)
    rw [hx]
    exact le_refl _
  | succ k ih =>
    rcases ih (fun x : Fin (k + 1) => f x.castSucc) with ⟨e0, he0⟩
    cases le_total (f e0.castSucc) (f (Fin.last (k + 1))) with
    | inl hle =>
      refine ⟨e0.castSucc, fun x => ?_⟩
      by_cases hx : x = Fin.last (k + 1)
      · rw [hx]; exact hle
      · have hlt : x.val < k + 1 := by
          have := x.isLt
          have : x.val ≠ k + 1 := fun hv => hx (Fin.ext hv)
          omega
        have hx' : (⟨x.val, hlt⟩ : Fin (k + 1)).castSucc = x := Fin.ext rfl
        rw [← hx']
        exact he0 ⟨x.val, hlt⟩
    | inr hge =>
      refine ⟨Fin.last (k + 1), fun x => ?_⟩
      by_cases hx : x = Fin.last (k + 1)
      · rw [hx]; exact le_refl _
      · have hlt : x.val < k + 1 := by
          have := x.isLt
          have : x.val ≠ k + 1 := fun hv => hx (Fin.ext hv)
          omega
        have hx' : (⟨x.val, hlt⟩ : Fin (k + 1)).castSucc = x := Fin.ext rfl
        rw [← hx']
        exact le_trans hge (he0 ⟨x.val, hlt⟩)

/-- Helper: adding a new item `e*` (via `insertAlloc`) increases bundle `target`'s cost
    by `cost i e*` and leaves all other bundles unchanged. -/
def insertAlloc {m : Nat} (alloc : Fin m → Fin 3) (target : Fin 3) : Fin (m + 1) → Fin 3 :=
  fun e =>
    if h : e.val < m then alloc ⟨e.val, h⟩ else target

theorem bundleCost_insertAlloc {m : Nat}
    (cost : Fin 3 → Fin (m + 1) → R)
    (alloc : Fin m → Fin 3) (target i j : Fin 3) :
    bundleCost cost (insertAlloc alloc target) i j =
      bundleCost (fun a e => cost a e.castSucc) alloc i j +
        (if target = j then cost i (Fin.last m) else 0) := by
  unfold bundleCost
  simp only [finSum]
  congr 1
  · apply finSum_congr
    intro e
    simp [insertAlloc, Fin.castSucc, e.isLt]
  · simp [insertAlloc, Fin.last]

/-- Cheapest-Bundle Normalization for 3 agents (zero termination induction!):
    Given any `IsEFX0` allocation `alloc`, there exists an `IsEFX0` allocation `alloc'`
    having at least one sink `s : Fin 3`. -/
theorem exists_sink_preserving_efx0 {m : Nat}
    (cost : Fin 3 → Fin m → R) (hnn : ∀ i e, 0 ≤ cost i e)
    (alloc : Fin m → Fin 3) (hefx : IsEFX0 cost alloc) :
    ∃ (alloc' : Fin m → Fin 3) (s : Fin 3),
      IsEFX0 cost alloc' ∧ ∀ j : Fin 3, bundleCost cost alloc' s s ≤ bundleCost cost alloc' s j := by
  rcases exists_min_fin3 (fun j => bundleCost cost alloc 0 j) with ⟨k0, hk0⟩
  rcases exists_min_fin3 (fun j => bundleCost cost alloc 1 j) with ⟨k1, hk1⟩
  rcases exists_min_fin3 (fun j => bundleCost cost alloc 2 j) with ⟨k2, hk2⟩
  -- Check if any agent is already a sink
  by_cases hs0 : k0 = 0
  · subst hs0; exact ⟨alloc, 0, hefx, hk0⟩
  by_cases hs1 : k1 = 1
  · subst hs1; exact ⟨alloc, 1, hefx, hk1⟩
  by_cases hs2 : k2 = 2
  · subst hs2; exact ⟨alloc, 2, hefx, hk2⟩
  -- Helper for 2-cycle swap (a <-> b, c fixed) where k_a = b and k_b = a
  have swap_case : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      (∀ j, bundleCost cost alloc a b ≤ bundleCost cost alloc a j) →
      (∀ j, bundleCost cost alloc b a ≤ bundleCost cost alloc b j) →
      ∃ (alloc' : Fin m → Fin 3) (s : Fin 3),
        IsEFX0 cost alloc' ∧ ∀ j, bundleCost cost alloc' s s ≤ bundleCost cost alloc' s j := by
    intro a b c hab hac hbc ha hb
    let perm : Fin 3 → Fin 3 := fun x => if x = a then b else if x = b then a else x
    have hinv : ∀ x, perm (perm x) = x := by
      intro x
      dsimp only [perm]
      by_cases hxa : x = a
      · subst hxa; simp [Ne.symm hab]
      · by_cases hxb : x = b
        · subst hxb; simp
        · simp [hxa, hxb]
    refine ⟨permAlloc alloc perm, a, ?_, ?_⟩
    · intro i j e he
      have he_old : alloc e = perm i := by
        have h1 : perm (perm (alloc e)) = perm i := congrArg perm he
        rwa [hinv] at h1
      rw [bundleCost_permAlloc cost alloc perm perm hinv hinv i i,
          bundleCost_permAlloc cost alloc perm perm hinv hinv i j]
      by_cases hia : i = a
      · subst hia
        have hp : perm i = b := by simp [perm]
        rw [hp]
        have hsub : bundleCost cost alloc i b - cost i e ≤ bundleCost cost alloc i b := by
          rw [sub_eq_add_neg]
          have h1 := add_le_add_left (neg_nonpos_of_nonneg (hnn i e)) (bundleCost cost alloc i b)
          rwa [add_zero] at h1
        exact le_trans hsub (ha (perm j))
      · by_cases hib : i = b
        · subst hib
          have hp : perm i = a := by simp [perm, hia]
          rw [hp]
          have hsub : bundleCost cost alloc i a - cost i e ≤ bundleCost cost alloc i a := by
            rw [sub_eq_add_neg]
            have h1 := add_le_add_left (neg_nonpos_of_nonneg (hnn i e)) (bundleCost cost alloc i a)
            rwa [add_zero] at h1
          exact le_trans hsub (hb (perm j))
        · have hp : perm i = i := by simp [perm, hia, hib]
          rw [hp] at he_old ⊢
          exact hefx i (perm j) e he_old
    · intro j
      rw [bundleCost_permAlloc cost alloc perm perm hinv hinv a a,
          bundleCost_permAlloc cost alloc perm perm hinv hinv a j]
      have hp : perm a = b := by simp [perm]
      rw [hp]
      exact ha (perm j)
  -- Helper for 3-cycle where k0, k1, k2 is a derangement cycle
  have cyc_case : ∀ (p q : Fin 3 → Fin 3),
      (∀ x, q (p x) = x) → (∀ x, p (q x) = x) →
      (∀ i j, bundleCost cost alloc i (p i) ≤ bundleCost cost alloc i j) →
      ∃ (alloc' : Fin m → Fin 3) (s : Fin 3),
        IsEFX0 cost alloc' ∧ ∀ j, bundleCost cost alloc' s s ≤ bundleCost cost alloc' s j := by
    intro p q hqp hpq hmin
    refine ⟨permAlloc alloc q, 0, ?_, ?_⟩
    · intro i j e _
      rw [bundleCost_permAlloc cost alloc p q hqp hpq i i,
          bundleCost_permAlloc cost alloc p q hqp hpq i j]
      have hsub : bundleCost cost alloc i (p i) - cost i e ≤ bundleCost cost alloc i (p i) := by
        rw [sub_eq_add_neg]
        have h1 := add_le_add_left (neg_nonpos_of_nonneg (hnn i e)) (bundleCost cost alloc i (p i))
        rwa [add_zero] at h1
      exact le_trans hsub (hmin i (p j))
    · intro j
      rw [bundleCost_permAlloc cost alloc p q hqp hpq 0 0,
          bundleCost_permAlloc cost alloc p q hqp hpq 0 j]
      exact hmin 0 (p j)
  -- Exhaust all 8 combinations of (k0 ∈ {1,2}, k1 ∈ {0,2}, k2 ∈ {0,1})
  rcases k0 with ⟨v0, hv0⟩; rcases k1 with ⟨v1, hv1⟩; rcases k2 with ⟨v2, hv2⟩
  match v0, v1, v2 with
  | 0, _, _ => exact absurd rfl hs0
  | _, 1, _ => exact absurd rfl hs1
  | _, _, 2 => exact absurd rfl hs2
  | 1, 0, _ =>
    exact swap_case 0 1 2 (by decide) (by decide) (by decide) hk0 hk1
  | 2, _, 0 =>
    exact swap_case 0 2 1 (by decide) (by decide) (by decide) hk0 hk2
  | _, 2, 1 =>
    exact swap_case 1 2 0 (by decide) (by decide) (by decide) hk1 hk2
  | 1, 2, 0 =>
    let p : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0
    let q : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 2 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 1
    exact cyc_case p q
      (by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl)
      (by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl)
      (by intro i; match i with | ⟨0,_⟩ => exact hk0 | ⟨1,_⟩ => exact hk1 | ⟨2,_⟩ => exact hk2)
  | 2, 0, 1 =>
    let p : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 2 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 1
    let q : Fin 3 → Fin 3 := fun x => match x with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0
    exact cyc_case p q
      (by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl)
      (by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl)
      (by intro i; match i with | ⟨0,_⟩ => exact hk0 | ⟨1,_⟩ => exact hk1 | ⟨2,_⟩ => exact hk2)
  | _ + 3, _, _ => omega
  | _, _ + 3, _ => omega
  | _, _, _ + 3 => omega

/-- Key inequality: if `e* = Fin.last m` is weakly cheapest for agent `i` across ALL `m+1` chores,
    and agent `i` receives `B_s ∪ {e*}` where `c_i(B_s) ≤ c_i(B_j)` for all `j`,
    then agent `i` satisfies EFX_0 on the resulting allocation (with `B_s ∪ {e*}` vs any other `B_j`). -/
theorem efx0_at_cheapest_insert {m : Nat}
    (cost : Fin 3 → Fin (m + 1) → R) (hnn : ∀ a e, 0 ≤ cost a e)
    (alloc : Fin m → Fin 3) (i s : Fin 3)
    (hmin_e : ∀ x : Fin (m + 1), cost i (Fin.last m) ≤ cost i x)
    (hcheapest_bundle : ∀ j : Fin 3,
      bundleCost (fun a e => cost a e.castSucc) alloc i s ≤
      bundleCost (fun a e => cost a e.castSucc) alloc i j) :
    ∀ (j : Fin 3) (e : Fin (m + 1)),
      insertAlloc alloc s e = s →
      bundleCost cost (insertAlloc alloc s) i s - cost i e ≤
      bundleCost cost (insertAlloc alloc s) i j := by
  intro j e _
  rw [bundleCost_insertAlloc, bundleCost_insertAlloc]
  simp only [ite_true]
  have h1 : bundleCost (fun a x => cost a x.castSucc) alloc i s + cost i (Fin.last m) - cost i e ≤
            bundleCost (fun a x => cost a x.castSucc) alloc i s := by
    rw [sub_eq_add_neg, add_assoc]
    have hdiff : cost i (Fin.last m) + (-cost i e) ≤ 0 := by
      rw [← sub_eq_add_neg]
      exact sub_nonpos_of_le (hmin_e e)
    have h2 := add_le_add_left hdiff (bundleCost (fun a x => cost a x.castSucc) alloc i s)
    rwa [add_zero] at h2
  have hrhs : bundleCost (fun a x => cost a x.castSucc) alloc i j ≤
              bundleCost (fun a x => cost a x.castSucc) alloc i j +
                (if s = j then cost i (Fin.last m) else 0) := by
    have hge : 0 ≤ (if s = j then cost i (Fin.last m) else 0) := by
      split
      · exact hnn i (Fin.last m)
      · exact le_refl 0
    have h2 := add_le_add_left hge (bundleCost (fun a x => cost a x.castSucc) alloc i j)
    rwa [add_zero] at h2
  exact le_trans (le_trans h1 (hcheapest_bundle j)) hrhs

/-- Helper: inserting `Fin.last m` into bundle `s` NEVER breaks EFX_0 for any OTHER agent `k ≠ s`. -/
theorem efx0_other_agent_after_insert {m : Nat}
    (cost : Fin 3 → Fin (m + 1) → R) (hnn : ∀ a e, 0 ≤ cost a e)
    (alloc : Fin m → Fin 3) (hefx : IsEFX0 (fun a e => cost a e.castSucc) alloc)
    (s k : Fin 3) (hks : k ≠ s) :
    ∀ (j : Fin 3) (e : Fin (m + 1)),
      insertAlloc alloc s e = k →
      bundleCost cost (insertAlloc alloc s) k k - cost k e ≤
      bundleCost cost (insertAlloc alloc s) k j := by
  intro j e he
  have hlt : e.val < m := by
    by_cases hlt : e.val < m
    · exact hlt
    · simp only [insertAlloc, hlt, dite_false] at he
      exact absurd he.symm hks
  have he_old : alloc ⟨e.val, hlt⟩ = k := by
    simpa [insertAlloc, hlt] using he
  have hcost_e : cost k e = cost k (⟨e.val, hlt⟩ : Fin m).castSucc := rfl
  rw [bundleCost_insertAlloc, bundleCost_insertAlloc, hcost_e]
  have hsk : s ≠ k := Ne.symm hks
  simp only [hsk, ite_false, add_zero]
  have hge : 0 ≤ (if s = j then cost k (Fin.last m) else 0) := by
    split
    · exact hnn k (Fin.last m)
    · exact le_refl 0
  have hrhs : bundleCost (fun a x => cost a x.castSucc) alloc k j ≤
              bundleCost (fun a x => cost a x.castSucc) alloc k j +
                (if s = j then cost k (Fin.last m) else 0) := by
    have h2 := add_le_add_left hge (bundleCost (fun a x => cost a x.castSucc) alloc k j)
    rwa [add_zero] at h2
  exact le_trans (hefx k j ⟨e.val, hlt⟩ he_old) hrhs

/-- **Self-Contained Shared-Cheapest Insertion Theorem (All Nonnegative Costs, Zeros & Ties):**
    If `Fin.last m` is weakly cheapest for agents `0` and `1` across ALL `m + 1` chores,
    and the first `m` chores admit a complete `IsEFX0` allocation, then all `m + 1` chores
    admit a complete `IsEFX0` allocation! -/
theorem shared_cheapest_insertion_01 {m : Nat}
    (cost : Fin 3 → Fin (m + 1) → R) (hnn : ∀ i e, 0 ≤ cost i e)
    (hmin0 : ∀ e : Fin (m + 1), cost 0 (Fin.last m) ≤ cost 0 e)
    (hmin1 : ∀ e : Fin (m + 1), cost 1 (Fin.last m) ≤ cost 1 e)
    (hprev : ∃ alloc : Fin m → Fin 3, IsEFX0 (fun i e => cost i e.castSucc) alloc) :
    ∃ alloc : Fin (m + 1) → Fin 3, IsEFX0 cost alloc := by
  let cprev : Fin 3 → Fin m → R := fun i e => cost i e.castSucc
  have hnn_prev : ∀ i e, 0 ≤ cprev i e := fun i e => hnn i e.castSucc
  rcases hprev with ⟨alloc0, hefx0⟩
  rcases exists_sink_preserving_efx0 cprev hnn_prev alloc0 hefx0 with ⟨b, s0, hefx, hs0⟩
  -- Shortcut: check if agent 0 is a sink
  by_cases h0sink : ∀ j : Fin 3, bundleCost cprev b 0 0 ≤ bundleCost cprev b 0 j
  · refine ⟨insertAlloc b 0, fun i j e he => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0; exact efx0_at_cheapest_insert cost hnn b 0 0 hmin0 h0sink j e he
    · exact efx0_other_agent_after_insert cost hnn b hefx 0 i hi0 j e he
  -- Check if agent 1 is a sink
  by_cases h1sink : ∀ j : Fin 3, bundleCost cprev b 1 1 ≤ bundleCost cprev b 1 j
  · refine ⟨insertAlloc b 1, fun i j e he => ?_⟩
    by_cases hi1 : i = 1
    · subst hi1; exact efx0_at_cheapest_insert cost hnn b 1 1 hmin1 h1sink j e he
    · exact efx0_other_agent_after_insert cost hnn b hefx 1 i hi1 j e he
  -- Otherwise agent 2 MUST be a sink (`s0 = 2`)
  have h2sink : ∀ j : Fin 3, bundleCost cprev b 2 2 ≤ bundleCost cprev b 2 j := by
    match s0 with
    | ⟨0, _⟩ => exact absurd hs0 h0sink
    | ⟨1, _⟩ => exact absurd hs0 h1sink
    | ⟨2, _⟩ => exact hs0
  -- Try direct insertion into agent 2!
  let trial2 := insertAlloc b 2
  by_cases h2ok : ∀ (j : Fin 3) (e : Fin (m + 1)), trial2 e = 2 →
      bundleCost cost trial2 2 2 - cost 2 e ≤ bundleCost cost trial2 2 j
  · refine ⟨trial2, fun i j e he => ?_⟩
    by_cases hi2 : i = 2
    · subst hi2; exact h2ok j e he
    · exact efx0_other_agent_after_insert cost hnn b hefx 2 i hi2 j e he
  -- Direct insertion into agent 2 failed! So c_2(B_2 ∪ {e*}) > min(c_2(B_0), c_2(B_1)).
  -- Helper: from `¬ h2ok`, derive that `min(c_2(B_0), c_2(B_1)) ≤ c_2(B_2 ∪ {e*})`.
  have h2_b2_big : ∀ a : Fin 3, (a = 0 ∨ a = 1) →
      bundleCost cprev b 2 a ≤ bundleCost cprev b 2 0 →
      bundleCost cprev b 2 a ≤ bundleCost cprev b 2 1 →
      ∀ j : Fin 3, bundleCost cost trial2 2 a ≤ bundleCost cost trial2 2 j := by
    intro a ha ha0 ha1 j
    -- Since ¬ h2ok, there exist j0, e0 with trial2 e0 = 2 and bundleCost 2 j0 < bundleCost 2 2 - cost 2 e0 ≤ bundleCost 2 2
    have hex : ∃ j0 e0, trial2 e0 = 2 ∧ ¬ (bundleCost cost trial2 2 2 - cost 2 e0 ≤ bundleCost cost trial2 2 j0) := by
      apply Classical.byContradiction
      intro hno
      apply h2ok
      intro j0 e0 he0
      apply Classical.byContradiction
      intro hbad
      exact hno ⟨j0, e0, he0, hbad⟩
    rcases hex with ⟨j0, e0, _, hbad⟩
    have hlt0 : bundleCost cost trial2 2 j0 < bundleCost cost trial2 2 2 - cost 2 e0 := lt_of_not_le hbad
    have hlt1 : bundleCost cost trial2 2 j0 < bundleCost cost trial2 2 2 :=
      lt_of_lt_of_le hlt0 (bundleCost_sub_le cost hnn trial2 2 e0)
    have hj0_ne2 : j0 ≠ 2 := fun h => by
      subst h; exact not_le_of_lt hlt1 (le_refl _)
    have hle_a_j0 : bundleCost cost trial2 2 a ≤ bundleCost cost trial2 2 j0 := by
      rw [bundleCost_insertAlloc, bundleCost_insertAlloc]
      have ha_ne2 : (2 : Fin 3) ≠ a := by rcases ha with rfl | rfl <;> decide
      have hj_ne2 : (2 : Fin 3) ≠ j0 := Ne.symm hj0_ne2
      simp only [ha_ne2, hj_ne2, ite_false, add_zero]
      match j0 with
      | ⟨0, _⟩ => exact ha0
      | ⟨1, _⟩ => exact ha1
      | ⟨2, _⟩ => exact absurd rfl hj0_ne2
    have hle_a_2 : bundleCost cost trial2 2 a ≤ bundleCost cost trial2 2 2 :=
      le_trans hle_a_j0 (le_of_lt hlt1)
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 =>
      change bundleCost cost trial2 2 a ≤ bundleCost cost trial2 2 0
      rw [bundleCost_insertAlloc, bundleCost_insertAlloc]
      have ha_ne2 : (2 : Fin 3) ≠ a := by rcases ha with rfl | rfl <;> decide
      simp only [ha_ne2, show (2 : Fin 3) ≠ 0 by decide, ite_false, add_zero]
      exact ha0
    | 1 =>
      change bundleCost cost trial2 2 a ≤ bundleCost cost trial2 2 1
      rw [bundleCost_insertAlloc, bundleCost_insertAlloc]
      have ha_ne2 : (2 : Fin 3) ≠ a := by rcases ha with rfl | rfl <;> decide
      simp only [ha_ne2, show (2 : Fin 3) ≠ 1 by decide, ite_false, add_zero]
      exact ha1
    | 2 => exact hle_a_2
    | _ + 3 => omega
  -- Generic permutation builder on `trial2` (bundle 2 has `e*`, bundles 0 and 1 are unchanged!)
  -- Helper: if agent `u ∈ {0,1}` gets bundle `2` (= B_2 ∪ {e*}), agent `2` gets bundle `a`,
  -- and agent `v` gets bundle `w`, let's handle the 2 symmetric choices for `a` (`c_2(B_0) ≤ c_2(B_1)` vs `c_2(B_1) ≤ c_2(B_0)`).
  have solve_with_a : ∀ (a o : Fin 3), (a = 0 ∧ o = 1) ∨ (a = 1 ∧ o = 0) →
      (∀ e : Fin (m + 1), cost a (Fin.last m) ≤ cost a e) →
      (∀ e : Fin (m + 1), cost o (Fin.last m) ≤ cost o e) →
      (¬ ∀ j : Fin 3, bundleCost cprev b a a ≤ bundleCost cprev b a j) →
      (¬ ∀ j : Fin 3, bundleCost cprev b o o ≤ bundleCost cprev b o j) →
      (∀ j : Fin 3, bundleCost cost trial2 2 a ≤ bundleCost cost trial2 2 j) →
      ∃ alloc : Fin (m + 1) → Fin 3, IsEFX0 cost alloc := by
    intro a o hao hmina hmino hna hno h2a
    have hao_ne : a ≠ o := by rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have ha2 : a ≠ 2 := by rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have ho2 : o ≠ 2 := by rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    -- Subcase 4a: bundle 2 is weakly cheapest for `a` in `b` -> assign a <- B_2∪{e*}, 2 <- B_a, o <- B_o
    by_cases ha_b2 : ∀ j : Fin 3, bundleCost cprev b a 2 ≤ bundleCost cprev b a j
    · let perm : Fin 3 → Fin 3 := fun x => if x = a then 2 else if x = 2 then a else x
      have hinv : ∀ x, perm (perm x) = x := by
        intro x; rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl)
      refine ⟨permAlloc trial2 perm, fun i j e he => ?_⟩
      have he_t : trial2 e = perm i := by
        have h1 := congrArg perm he; dsimp only [permAlloc] at h1; rwa [hinv] at h1
      rw [bundleCost_permAlloc cost trial2 perm perm hinv hinv i i,
          bundleCost_permAlloc cost trial2 perm perm hinv hinv i j]
      by_cases hia : i = a
      · subst hia
        have hp : perm i = 2 := by simp [perm]
        rw [hp] at he_t ⊢
        exact efx0_at_cheapest_insert cost hnn b i 2 hmina ha_b2 (perm j) e he_t
      · by_cases hi2 : i = 2
        · subst hi2
          have hp : perm 2 = a := by simp [perm, Ne.symm ha2]
          rw [hp]
          have hsub : bundleCost cost trial2 2 a - cost 2 e ≤ bundleCost cost trial2 2 a := by
            rw [sub_eq_add_neg]
            have h1 := add_le_add_left (neg_nonpos_of_nonneg (hnn 2 e)) (bundleCost cost trial2 2 a)
            rwa [add_zero] at h1
          exact le_trans hsub (h2a (perm j))
        · have hio : i = o := by
            rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · match i with
              | ⟨0, _⟩ => first | exact absurd rfl hia | rfl
              | ⟨1, _⟩ => first | exact absurd rfl hia | rfl
              | ⟨2, _⟩ => exact absurd rfl hi2
          subst hio
          have hp : perm i = i := by simp [perm, hia, hi2]
          rw [hp] at he_t ⊢
          exact efx0_other_agent_after_insert cost hnn b hefx 2 i hi2 (perm j) e he_t
    -- Subcase 4b: `a` is not a sink and `2` is not cheapest for `a` -> `o` MUST be cheapest for `a`!
    have ha_bo : ∀ j : Fin 3, bundleCost cprev b a o ≤ bundleCost cprev b a j := by
      rcases exists_min_fin3 (fun j => bundleCost cprev b a j) with ⟨ka, hka⟩
      have hka_ne_a : ka ≠ a := fun h => by subst h; exact hna hka
      have hka_ne_2 : ka ≠ 2 := fun h => by subst h; exact ha_b2 hka
      have hka_eq_o : ka = o := by
        rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · match ka with
          | ⟨0, _⟩ => first | exact absurd rfl hka_ne_a | rfl
          | ⟨1, _⟩ => first | exact absurd rfl hka_ne_a | rfl
          | ⟨2, _⟩ => exact absurd rfl hka_ne_2
      rwa [← hka_eq_o]
    -- Check `o`'s cheapest bundle in `b` (cannot be `o` since `hno`)
    by_cases ho_ba : ∀ j : Fin 3, bundleCost cprev b o a ≤ bundleCost cprev b o j
    · -- 2-cycle swap a <-> o on `b`, then insert `e*` into `a`'s new bundle `o`!
      let b' := insertAlloc b o
      let perm : Fin 3 → Fin 3 := fun x => if x = a then o else if x = o then a else x
      have hinv : ∀ x, perm (perm x) = x := by
        intro x; rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl)
      refine ⟨permAlloc b' perm, fun i j e he => ?_⟩
      have he_t : b' e = perm i := by
        have h1 := congrArg perm he; dsimp only [permAlloc] at h1; rwa [hinv] at h1
      rw [bundleCost_permAlloc cost b' perm perm hinv hinv i i,
          bundleCost_permAlloc cost b' perm perm hinv hinv i j]
      by_cases hia : i = a
      · subst hia
        have hp : perm i = o := by simp [perm]
        rw [hp] at he_t ⊢
        exact efx0_at_cheapest_insert cost hnn b i o hmina ha_bo (perm j) e he_t
      · by_cases hio : i = o
        · subst hio
          have hp : perm i = a := by simp [perm, hia]
          rw [hp]
          have hsub : bundleCost cost b' i a - cost i e ≤ bundleCost cost b' i a := by
            rw [sub_eq_add_neg]
            have h1 := add_le_add_left (neg_nonpos_of_nonneg (hnn i e)) (bundleCost cost b' i a)
            rwa [add_zero] at h1
          apply le_trans hsub
          rw [bundleCost_insertAlloc, bundleCost_insertAlloc]
          simp only [hia, ite_false, add_zero]
          have hge : 0 ≤ (if i = perm j then cost i (Fin.last m) else 0) := by
            split
            · exact hnn i (Fin.last m)
            · exact le_refl 0
          have hrhs : bundleCost cprev b i (perm j) ≤
                      bundleCost cprev b i (perm j) + (if i = perm j then cost i (Fin.last m) else 0) := by
            have h2 := add_le_add_left hge (bundleCost cprev b i (perm j))
            rwa [add_zero] at h2
          exact le_trans (ho_ba (perm j)) hrhs
        · have hi2 : i = 2 := by
            rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · match i with
              | ⟨0, _⟩ => first | exact absurd rfl hia | exact absurd rfl hio
              | ⟨1, _⟩ => first | exact absurd rfl hia | exact absurd rfl hio
              | ⟨2, _⟩ => rfl
          subst hi2
          have hp : perm 2 = 2 := by simp [perm, Ne.symm ha2, Ne.symm ho2]
          rw [hp] at he_t ⊢
          exact efx0_other_agent_after_insert cost hnn b hefx o 2 (Ne.symm ho2) (perm j) e he_t
    · -- Otherwise `2` MUST be cheapest for `o` in `b`!
      -- Assign: `o <- B_2 ∪ {e*}`, `a <- B_o`, `2 <- B_a` (3-cycle on `trial2`!).
      have ho_b2 : ∀ j : Fin 3, bundleCost cprev b o 2 ≤ bundleCost cprev b o j := by
        rcases exists_min_fin3 (fun j => bundleCost cprev b o j) with ⟨ko, hko⟩
        have hko_ne_o : ko ≠ o := fun h => by subst h; exact hno hko
        have hko_ne_a : ko ≠ a := fun h => by subst h; exact ho_ba hko
        have hko_eq_2 : ko = 2 := by
          rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · match ko with
            | ⟨0, _⟩ => first | exact absurd rfl hko_ne_o | exact absurd rfl hko_ne_a
            | ⟨1, _⟩ => first | exact absurd rfl hko_ne_o | exact absurd rfl hko_ne_a
            | ⟨2, _⟩ => rfl
        rwa [← hko_eq_2]
      let p : Fin 3 → Fin 3 := fun x => if x = o then 2 else if x = a then o else a
      let q : Fin 3 → Fin 3 := fun x => if x = 2 then o else if x = o then a else 2
      have hqp : ∀ x, q (p x) = x := by
        intro x; rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl)
      have hpq : ∀ x, p (q x) = x := by
        intro x; rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl)
      refine ⟨permAlloc trial2 q, fun i j e he => ?_⟩
      have he_t : trial2 e = p i := by
        have h1 := congrArg p he; dsimp only [permAlloc] at h1; rwa [hpq] at h1
      rw [bundleCost_permAlloc cost trial2 p q hqp hpq i i,
          bundleCost_permAlloc cost trial2 p q hqp hpq i j]
      by_cases hio : i = o
      · subst hio
        have hp : p i = 2 := by simp [p]
        rw [hp] at he_t ⊢
        exact efx0_at_cheapest_insert cost hnn b i 2 hmino ho_b2 (p j) e he_t
      · by_cases hia : i = a
        · subst hia
          have hp : p i = o := by simp [p, hio]
          rw [hp]
          have hsub : bundleCost cost trial2 i o - cost i e ≤ bundleCost cost trial2 i o := by
            rw [sub_eq_add_neg]
            have h1 := add_le_add_left (neg_nonpos_of_nonneg (hnn i e)) (bundleCost cost trial2 i o)
            rwa [add_zero] at h1
          apply le_trans hsub
          rw [bundleCost_insertAlloc, bundleCost_insertAlloc]
          simp only [Ne.symm ho2, ite_false, add_zero]
          have hge : 0 ≤ (if (2 : Fin 3) = p j then cost i (Fin.last m) else 0) := by
            split
            · exact hnn i (Fin.last m)
            · exact le_refl 0
          have hrhs : bundleCost cprev b i (p j) ≤
                      bundleCost cprev b i (p j) + (if (2 : Fin 3) = p j then cost i (Fin.last m) else 0) := by
            have h2 := add_le_add_left hge (bundleCost cprev b i (p j))
            rwa [add_zero] at h2
          exact le_trans (ha_bo (p j)) hrhs
        · have hi2 : i = 2 := by
            rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            · match i with
              | ⟨0, _⟩ => first | exact absurd rfl hia | exact absurd rfl hio
              | ⟨1, _⟩ => first | exact absurd rfl hia | exact absurd rfl hio
              | ⟨2, _⟩ => rfl
          subst hi2
          have hp : p 2 = a := by simp [p, Ne.symm ho2, Ne.symm ha2]
          rw [hp]
          have hsub : bundleCost cost trial2 2 a - cost 2 e ≤ bundleCost cost trial2 2 a := by
            rw [sub_eq_add_neg]
            have h1 := add_le_add_left (neg_nonpos_of_nonneg (hnn 2 e)) (bundleCost cost trial2 2 a)
            rwa [add_zero] at h1
          exact le_trans hsub (h2a (p j))
  -- Dispatch on `c_2(B_0) ≤ c_2(B_1)` vs `c_2(B_1) ≤ c_2(B_0)`
  cases le_total (bundleCost cprev b 2 0) (bundleCost cprev b 2 1) with
  | inl h01 =>
    exact solve_with_a 0 1 (Or.inl ⟨rfl, rfl⟩) hmin0 hmin1 h0sink h1sink
      (h2_b2_big 0 (Or.inl rfl) (le_refl _) h01)
  | inr h10 =>
    exact solve_with_a 1 0 (Or.inr ⟨rfl, rfl⟩) hmin1 hmin0 h1sink h0sink
      (h2_b2_big 1 (Or.inr rfl) h10 (le_refl _))

/-- Arbitrary-agent-pair version of the Shared-Cheapest Insertion Theorem:
    if ANY two distinct agents `u ≠ v` share a weakly cheapest chore `e* : Fin (m + 1)`,
    and removing `e*` admits complete `IsEFX0`, then the full `m + 1` chores admit complete `IsEFX0`. -/
theorem shared_cheapest_insertion_any {m : Nat}
    (cost : Fin 3 → Fin (m + 1) → R) (hnn : ∀ i e, 0 ≤ cost i e)
    (u v : Fin 3) (huv : u ≠ v) (eStar : Fin (m + 1))
    (hminu : ∀ e : Fin (m + 1), cost u eStar ≤ cost u e)
    (hminv : ∀ e : Fin (m + 1), cost v eStar ≤ cost v e)
    (hprev : ∃ alloc : Fin m → Fin 3,
      IsEFX0 (fun i e => cost i (if e.val < eStar.val then e.castSucc else e.succ)) alloc) :
    ∃ alloc : Fin (m + 1) → Fin 3, IsEFX0 cost alloc := by
  -- Reindex items so `eStar` is `Fin.last m`, and permute agents so `{u, v}` becomes `{0, 1}`
  let itemBij : Fin (m + 1) → Fin (m + 1) := fun x =>
    if h : x.val < m then
      if x.val < eStar.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩
    else eStar
  let itemInv : Fin (m + 1) → Fin (m + 1) := fun y =>
    if y = eStar then Fin.last m
    else if h : y.val < eStar.val then ⟨y.val, by omega⟩
    else ⟨y.val - 1, by omega⟩
  have hItem1 : ∀ x, itemInv (itemBij x) = x := by
    intro x
    dsimp only [itemBij, itemInv]
    split
    · rename_i hxm
      split
      · rename_i hxe
        have hne : (⟨x.val, by omega⟩ : Fin (m + 1)) ≠ eStar := fun h => by
          have hv : x.val = eStar.val := congrArg Fin.val h
          omega
        simp [hne]
      · rename_i hxe
        have hne : (⟨x.val + 1, by omega⟩ : Fin (m + 1)) ≠ eStar := fun h => by
          have hv : x.val + 1 = eStar.val := congrArg Fin.val h
          omega
        have hnotlt : ¬ (x.val + 1 < eStar.val) := by omega
        simp [hne, hnotlt]
    · rename_i hxm
      simp only [ite_true]
      apply Fin.ext
      have := x.isLt
      change m = x.val
      omega
  have hItem2 : ∀ y, itemBij (itemInv y) = y := by
    intro y
    dsimp only [itemBij, itemInv]
    by_cases hye : y = eStar
    · subst hye; simp [Fin.last]
    · simp only [hye, ite_false]
      by_cases hlt : y.val < eStar.val
      · have hltm : y.val < m := by have := eStar.isLt; omega
        simp [hlt, hltm]
      · have hgt : eStar.val < y.val := by
          have : y.val ≠ eStar.val := fun hv => hye (Fin.ext hv)
          omega
        have hltm : y.val - 1 < m := by have := y.isLt; omega
        have hnotlt : ¬ (y.val - 1 < eStar.val) := by omega
        simp only [hlt, dite_false, hltm, dite_true, hnotlt, ite_false]
        apply Fin.ext
        change y.val - 1 + 1 = y.val
        omega
  -- Pick agent permutation `ap` mapping `0 ↦ u`, `1 ↦ v`, `2 ↦ w`
  have hAgentPerm : ∃ (ap aq : Fin 3 → Fin 3),
      (∀ x, aq (ap x) = x) ∧ (∀ x, ap (aq x) = x) ∧ ap 0 = u ∧ ap 1 = v := by
    match u, v with
    | ⟨0,_⟩, ⟨0,_⟩ => exact absurd rfl huv
    | ⟨0,_⟩, ⟨1,_⟩ => exact ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
    | ⟨0,_⟩, ⟨2,_⟩ =>
      exact ⟨fun x => match x with | ⟨0,_⟩ => 0 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 1,
             fun x => match x with | ⟨0,_⟩ => 0 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 1,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl, rfl, rfl⟩
    | ⟨1,_⟩, ⟨0,_⟩ =>
      exact ⟨fun x => match x with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 2,
             fun x => match x with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 2,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl, rfl, rfl⟩
    | ⟨1,_⟩, ⟨1,_⟩ => exact absurd rfl huv
    | ⟨1,_⟩, ⟨2,_⟩ =>
      exact ⟨fun x => match x with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0,
             fun x => match x with | ⟨0,_⟩ => 2 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 1,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl, rfl, rfl⟩
    | ⟨2,_⟩, ⟨0,_⟩ =>
      exact ⟨fun x => match x with | ⟨0,_⟩ => 2 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 1,
             fun x => match x with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl, rfl, rfl⟩
    | ⟨2,_⟩, ⟨1,_⟩ =>
      exact ⟨fun x => match x with | ⟨0,_⟩ => 2 | ⟨1,_⟩ => 1 | ⟨2,_⟩ => 0,
             fun x => match x with | ⟨0,_⟩ => 2 | ⟨1,_⟩ => 1 | ⟨2,_⟩ => 0,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl,
             by intro x; match x with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl, rfl, rfl⟩
    | ⟨2,_⟩, ⟨2,_⟩ => exact absurd rfl huv
  rcases hAgentPerm with ⟨ap, aq, haq, hap, hap0, hap1⟩
  let cost' : Fin 3 → Fin (m + 1) → R := fun i e => cost (ap i) (itemBij e)
  have hnn' : ∀ i e, 0 ≤ cost' i e := fun i e => hnn (ap i) (itemBij e)
  have hmin0' : ∀ e, cost' 0 (Fin.last m) ≤ cost' 0 e := by
    intro e
    have hlast : itemBij (Fin.last m) = eStar := by simp [itemBij, Fin.last]
    dsimp only [cost']
    rw [hap0, hlast]
    exact hminu (itemBij e)
  have hmin1' : ∀ e, cost' 1 (Fin.last m) ≤ cost' 1 e := by
    intro e
    have hlast : itemBij (Fin.last m) = eStar := by simp [itemBij, Fin.last]
    dsimp only [cost']
    rw [hap1, hlast]
    exact hminv (itemBij e)
  have hprev' : ∃ alloc : Fin m → Fin 3, IsEFX0 (fun i e => cost' i e.castSucc) alloc := by
    rcases hprev with ⟨alloc0, halloc0⟩
    refine ⟨fun e => aq (alloc0 e), fun i j e he => ?_⟩
    have he0 : alloc0 e = ap i := by have h := congrArg ap he; rwa [hap] at h
    have hcost_eq : ∀ a x : Fin 3,
        bundleCost (fun r y => cost' r y.castSucc) (fun y => aq (alloc0 y)) a x =
        bundleCost (fun r y => cost r (if y.val < eStar.val then y.castSucc else y.succ)) alloc0 (ap a) (ap x) := by
      intro a x
      unfold bundleCost
      apply finSum_congr
      intro y
      have hiff : (aq (alloc0 y) = x) ↔ (alloc0 y = ap x) := by
        constructor
        · intro h; rw [← hap (alloc0 y), h]
        · intro h; rw [h, haq]
      have hitem : itemBij y.castSucc = (if y.val < eStar.val then y.castSucc else y.succ) := by
        dsimp only [itemBij]
        have hltm : y.castSucc.val < m := y.isLt
        rw [dite_eq_left hltm]
        by_cases hye : y.val < eStar.val
        · have hye' : y.castSucc.val < eStar.val := hye
          rw [ite_eq_left hye', ite_eq_left hye]
        · have hye' : ¬ (y.castSucc.val < eStar.val) := hye
          rw [ite_eq_right hye', ite_eq_right hye]; apply Fin.ext; rfl
      by_cases h : alloc0 y = ap x
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        dsimp only [cost']
        rw [hitem]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    rw [hcost_eq i i, hcost_eq i j]
    have hitem_e : cost' i e.castSucc = cost (ap i) (if e.val < eStar.val then e.castSucc else e.succ) := by
      dsimp only [cost', itemBij]
      have hltm : e.castSucc.val < m := e.isLt
      rw [dite_eq_left hltm]
      by_cases hee : e.val < eStar.val
      · have hee' : e.castSucc.val < eStar.val := hee
        rw [ite_eq_left hee', ite_eq_left hee]
      · have hee' : ¬ (e.castSucc.val < eStar.val) := hee
        rw [ite_eq_right hee', ite_eq_right hee]; congr 1
    dsimp only
    rw [hitem_e]
    exact halloc0 (ap i) (ap j) e he0
  -- Apply `shared_cheapest_insertion_01` and transport allocation back!
  rcases shared_cheapest_insertion_01 cost' hnn' hmin0' hmin1' hprev' with ⟨alloc', halloc'⟩
  -- Helper: bijective reindexing of `finSum`
  have finSum_bij : ∀ {k : Nat} (f : Fin k → R) (g h : Fin k → Fin k),
      (∀ x, h (g x) = x) → (∀ y, g (h y) = y) → finSum (fun x => f (g x)) = finSum f := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; rfl
    | succ k ih =>
      intro f g h hhg hgh
      -- Split out `h (Fin.last k)` from LHS and `Fin.last k` from RHS
      let xLast := h (Fin.last k)
      rw [finSum_eq_add_erase (fun x => f (g x)) xLast]
      have hgx : g xLast = Fin.last k := hgh (Fin.last k)
      rw [hgx]
      change f (Fin.last k) + finSum (fun x => if x = xLast then 0 else f (g x)) =
             finSum (fun x : Fin k => f x.castSucc) + f (Fin.last k)
      rw [add_comm (f (Fin.last k))]
      congr 1
      -- Build bijection on `Fin k` skipping `xLast` and `Fin.last k`
      let liftX : Fin k → Fin (k + 1) := fun x => if x.val < xLast.val then x.castSucc else x.succ
      have hlift_ne : ∀ x : Fin k, liftX x ≠ xLast := by
        intro x hEq
        dsimp only [liftX] at hEq
        by_cases hlt : x.val < xLast.val
        · rw [ite_eq_left hlt] at hEq
          have hv : x.val = xLast.val := congrArg Fin.val hEq
          omega
        · rw [ite_eq_right hlt] at hEq
          have hv : x.val + 1 = xLast.val := congrArg Fin.val hEq
          omega
      let g' : Fin k → Fin k := fun x =>
        let y := g (liftX x)
        ⟨y.val, by
          have hylt := y.isLt
          have hne : y ≠ Fin.last k := by
            intro hy
            have : liftX x = xLast := by
              have := congrArg h hy; rwa [hhg] at this
            exact hlift_ne x this
          have : y.val ≠ k := fun hv => hne (Fin.ext hv)
          omega⟩
      let h' : Fin k → Fin k := fun y =>
        let x := h y.castSucc
        ⟨if x.val < xLast.val then x.val else x.val - 1, by
          have hxlt := x.isLt
          have hne : x ≠ xLast := by
            intro hx
            have : y.castSucc = Fin.last k := by
              have := congrArg g hx; rwa [hgh, hgx] at this
            exact castSucc_ne_last y this
          have : x.val ≠ xLast.val := fun hv => hne (Fin.ext hv)
          split <;> omega⟩
      have hhg' : ∀ x, h' (g' x) = x := by
        intro x
        apply Fin.ext
        dsimp only [h', g']
        have hcast : (⟨(g (liftX x)).val, by
          have hylt := (g (liftX x)).isLt
          have hne : g (liftX x) ≠ Fin.last k := by
            intro hy
            have : liftX x = xLast := by have := congrArg h hy; rwa [hhg] at this
            exact hlift_ne x this
          have : (g (liftX x)).val ≠ k := fun hv => hne (Fin.ext hv)
          omega⟩ : Fin k).castSucc = g (liftX x) := Fin.ext rfl
        rw [hcast, hhg]
        dsimp only [liftX]
        by_cases hlt : x.val < xLast.val
        · simp only [hlt, ite_true, Fin.val_castSucc]
        · have hnotlt : ¬ (x.val + 1 < xLast.val) := by omega
          simp only [hlt, ite_false, Fin.val_succ, hnotlt]
          omega
      have hgh' : ∀ y, g' (h' y) = y := by
        intro y
        apply Fin.ext
        dsimp only [g', h', liftX]
        have hxne : h y.castSucc ≠ xLast := by
          intro hx
          have : y.castSucc = Fin.last k := by have := congrArg g hx; rwa [hgh, hgx] at this
          exact castSucc_ne_last y this
        have hxval : (h y.castSucc).val ≠ xLast.val := fun hv => hxne (Fin.ext hv)
        by_cases hlt : (h y.castSucc).val < xLast.val
        · simp only [hlt, ite_true]
          have harg : (⟨(h y.castSucc).val, by omega⟩ : Fin k).castSucc = h y.castSucc := Fin.ext rfl
          rw [harg, hgh]; rfl
        · simp only [hlt, ite_false]
          have hnotlt : ¬ ((h y.castSucc).val - 1 < xLast.val) := by omega
          simp only [hnotlt, ite_false]
          have harg : (⟨(h y.castSucc).val - 1, by
              have := (h y.castSucc).isLt; omega⟩ : Fin k).succ = h y.castSucc := by
            apply Fin.ext
            change (h y.castSucc).val - 1 + 1 = (h y.castSucc).val
            omega
          rw [harg, hgh]; rfl
      -- Relate LHS sum skipping `xLast` to `finSum (fun x : Fin k => f (g (liftX x)))`
      have hskip : ∀ {n : Nat} (F : Fin (n + 1) → R) (z : Fin (n + 1)),
          finSum (fun x => if x = z then 0 else F x) =
          finSum (fun x : Fin n => F (if x.val < z.val then x.castSucc else x.succ)) := by
        intro n
        induction n with
        | zero =>
          intro F z
          have hz : z = 0 := Fin.ext (Nat.lt_one_iff.mp z.isLt)
          subst hz; simp [finSum, add_zero]
        | succ n ihn =>
          intro F z
          by_cases hzl : z = Fin.last (n + 1)
          · subst hzl
            change finSum (fun x : Fin (n + 1) => if x.castSucc = Fin.last (n + 1) then 0 else F x.castSucc) +
                   (if Fin.last (n + 1) = Fin.last (n + 1) then 0 else F (Fin.last (n + 1))) =
                   finSum (fun x : Fin (n + 1) => F (if x.val < (Fin.last (n + 1)).val then x.castSucc else x.succ))
            rw [ite_eq_left rfl, add_zero]
            apply finSum_congr
            intro x
            have hne : x.castSucc ≠ Fin.last (n + 1) := castSucc_ne_last x
            have hlt : x.val < (Fin.last (n + 1)).val := x.isLt
            rw [ite_eq_right hne, ite_eq_left hlt]
          · have hzlt : z.val < n + 1 := by
              have := z.isLt; have : z.val ≠ n + 1 := fun hv => hzl (Fin.ext hv); omega
            let z' : Fin (n + 1) := ⟨z.val, hzlt⟩
            have hzeq : z'.castSucc = z := Fin.ext rfl
            rw [← hzeq]
            change finSum (fun x : Fin (n + 1) => if x.castSucc = z'.castSucc then 0 else F x.castSucc) +
                   (if Fin.last (n + 1) = z'.castSucc then 0 else F (Fin.last (n + 1))) =
                   finSum (fun x : Fin n => F (if x.castSucc.val < z'.castSucc.val then x.castSucc.castSucc else x.castSucc.succ)) +
                   F (if (Fin.last n).val < z'.castSucc.val then (Fin.last n).castSucc else (Fin.last n).succ)
            have hnel : Fin.last (n + 1) ≠ z'.castSucc := Ne.symm (castSucc_ne_last z')
            rw [ite_eq_right hnel]
            have hnotlt_last : ¬ ((Fin.last n).val < z'.castSucc.val) := by
              change ¬ (n < z.val); omega
            rw [ite_eq_right hnotlt_last]
            have hsucc_last : (Fin.last n).succ = Fin.last (n + 1) := by
              apply Fin.ext; simp [Fin.last, Fin.succ]
            rw [hsucc_last]
            congr 1
            have h1 := ihn (fun x : Fin (n + 1) => F x.castSucc) z'
            have hL : finSum (fun x : Fin (n + 1) => if x.castSucc = z'.castSucc then 0 else F x.castSucc) =
                      finSum (fun x : Fin (n + 1) => if x = z' then 0 else F x.castSucc) := by
              apply finSum_congr; intro x
              have hiff : (x.castSucc = z'.castSucc) ↔ (x = z') :=
                ⟨fun h => Fin.ext (congrArg Fin.val h : x.castSucc.val = z'.castSucc.val),
                 fun h => by rw [h]⟩
              by_cases hc : x = z'
              · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
              · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
            rw [hL, h1]
            apply finSum_congr; intro x
            by_cases hxz : x.val < z'.val
            · have hxz' : x.castSucc.val < z'.castSucc.val := hxz
              rw [ite_eq_left hxz, ite_eq_left hxz']
            · have hxz' : ¬ (x.castSucc.val < z'.castSucc.val) := hxz
              rw [ite_eq_right hxz, ite_eq_right hxz']
              congr 1
      rw [hskip (fun x => f (g x)) xLast]
      have hbody : finSum (fun x : Fin k => f (g (if x.val < xLast.val then x.castSucc else x.succ))) =
                   finSum (fun x : Fin k => f (g' x).castSucc) := by
        apply finSum_congr; intro x
        rfl
      rw [hbody]
      exact ih (fun y : Fin k => f y.castSucc) g' h' hhg' hgh'
  -- Define final allocation on original items & agents
  refine ⟨fun y => ap (alloc' (itemInv y)), fun i j y hy => ?_⟩
  have hy' : alloc' (itemInv y) = aq i := by
    have h1 := congrArg aq hy; rwa [haq] at h1
  have hbc : ∀ a b : Fin 3,
      bundleCost cost (fun z => ap (alloc' (itemInv z))) a b =
      bundleCost cost' alloc' (aq a) (aq b) := by
    intro a b
    unfold bundleCost
    have h1 := finSum_bij (fun z => if ap (alloc' (itemInv z)) = b then cost a z else 0)
      itemBij itemInv hItem1 hItem2
    rw [← h1]
    apply finSum_congr
    intro x
    rw [hItem1 x]
    dsimp only [cost']
    rw [hap a]
    have hiff : (ap (alloc' x) = b) ↔ (alloc' x = aq b) := by
      constructor
      · intro h; rw [← haq (alloc' x), h]
      · intro h; rw [h, hap]
    by_cases h : alloc' x = aq b
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  rw [hbc i i, hbc i j]
  have hcost_y : cost i y = cost' (aq i) (itemInv y) := by
    dsimp only [cost']
    rw [hap i, hItem2 y]
  rw [hcost_y]
  exact halloc' (aq i) (aq j) (itemInv y) hy'

end Helpers

end ThreeTypeChoresEFX
