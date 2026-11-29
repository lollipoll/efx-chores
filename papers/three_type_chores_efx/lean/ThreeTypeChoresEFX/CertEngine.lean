/-
  ThreeTypeChoresEFX/CertEngine.lean
  Pure-Lean-4 kernel verifier and soundness proof for the 250 equal-padding
  homogeneous Farkas decision-tree certificates in `CertData.lean`.
-/
import ThreeTypeChoresEFX.OrderedRing
import ThreeTypeChoresEFX.Defs
import ThreeTypeChoresEFX.CertData

namespace ThreeTypeChoresEFX

open LinOrdCommRing

/-- Lookup type ordering for canonical profile `profId ∈ {0, 1}` and agent `i ∈ {0, 1, 2}`.
    Returns `(ord0, ord1, ord2)` in increasing cost order. -/
def profOrder (profId i : Nat) : Fin 3 × Fin 3 × Fin 3 :=
  match profId, i with
  | 0, 0 => (0, 1, 2)
  | 0, 1 => (1, 0, 2)
  | 0, _ => (2, 0, 1)
  | _, 0 => (0, 1, 2)
  | _, 1 => (1, 2, 0)
  | _, _ => (2, 0, 1)

def getCount3 (b : Nat × Nat × Nat) (t : Fin 3) : Nat :=
  match t with
  | ⟨0, _⟩ => b.1
  | ⟨1, _⟩ => b.2.1
  | ⟨2, _⟩ => b.2.2

def getBundle (sa : SeedAlloc) (j : Fin 3) : Nat × Nat × Nat :=
  match j with
  | ⟨0, _⟩ => sa.1
  | ⟨1, _⟩ => sa.2.1
  | ⟨2, _⟩ => sa.2.2

def isPadded (c0 c1 c2 : Nat) (t : Fin 3) : Bool :=
  match t with
  | ⟨0, _⟩ => decide (c0 ≥ 3)
  | ⟨1, _⟩ => decide (c1 ≥ 3)
  | ⟨2, _⟩ => decide (c2 ≥ 3)

def inSupport (c0 c1 c2 : Nat) (b : Nat × Nat × Nat) (t : Fin 3) : Bool :=
  isPadded c0 c1 c2 t || decide (getCount3 b t > 0)

def cheapestInOrder (c0 c1 c2 : Nat) (b : Nat × Nat × Nat) (ord : Fin 3 × Fin 3 × Fin 3) : Option (Fin 3) :=
  if inSupport c0 c1 c2 b ord.1 then some ord.1
  else if inSupport c0 c1 c2 b ord.2.1 then some ord.2.1
  else if inSupport c0 c1 c2 b ord.2.2 then some ord.2.2
  else none

/-- Exact list of homogeneous EFX_0 linear forms `(a, b, c)` for agent `i` on `sa`,
    ordered in agent `i`'s increasing cost order `ord = (o0, o1, o2)`. -/
def efxFormsFor (profId c0 c1 c2 : Nat) (sa : SeedAlloc) (i : Fin 3) : List (Int × Int × Int) :=
  let ord := profOrder profId i.val
  let bi := getBundle sa i
  match cheapestInOrder c0 c1 c2 bi ord with
  | none => []
  | some ch =>
    let mkForm (j : Fin 3) : Int × Int × Int :=
      let bj := getBundle sa j
      let coef (t : Fin 3) : Int :=
        Int.ofNat (getCount3 bi t) - Int.ofNat (getCount3 bj t) - (if t == ch then 1 else 0)
      (coef ord.1, coef ord.2.1, coef ord.2.2)
    ([0, 1, 2] : List (Fin 3)).filter (fun j => j != i) |>.map mkForm

def checkFarkas (active : List (Int × Int × Int)) (fw : FarkasWit) (target : Int × Int × Int) : Bool :=
  decide (0 < fw.M) &&
  decide (sumWeightedTriples fw.ws active =
    (Int.ofNat fw.M * target.1, Int.ofNat fw.M * target.2.1, Int.ofNat fw.M * target.2.2 + Int.ofNat fw.D))

def checkFarkasList (active : List (Int × Int × Int)) : List FarkasWit → List (Int × Int × Int) → Bool
  | [], [] => true
  | fw :: fws, tgt :: tgts => checkFarkas active fw tgt && checkFarkasList active fws tgts
  | _, _ => false

def baseConeIneqs : List (Int × Int × Int) :=
  [(-1, 0, 0), (1, -1, 0), (0, 1, -1)]

def checkTree (profId c0 c1 c2 : Nat) (cands : List SeedAlloc) (i : Fin 3)
    (active : List (Int × Int × Int)) : DecTree → Bool
  | DecTree.leaf entries =>
    entries.all fun (cid, fwits) =>
      match cands[cid]? with
      | none => false
      | some sa => checkFarkasList active fwits (efxFormsFor profId c0 c1 c2 sa i)
  | DecTree.split line leC geC =>
    checkTree profId c0 c1 c2 cands i (active ++ [line]) leC &&
    checkTree profId c0 c1 c2 cands i (active ++ [(-line.1, -line.2.1, -line.2.2)]) geC

def leafCids : DecTree → List (List Nat)
  | DecTree.leaf entries => [entries.map Prod.fst]
  | DecTree.split _ leC geC => leafCids leC ++ leafCids geC

def checkSeedAllocSums (s0 s1 s2 : Nat) (sa : SeedAlloc) : Bool :=
  let (b0, b1, b2) := sa
  decide (b0.1 + b1.1 + b2.1 = s0) &&
  decide (b0.2.1 + b1.2.1 + b2.2.1 = s1) &&
  decide (b0.2.2 + b1.2.2 + b2.2.2 = s2)

def checkSeedClass (c s : Nat) : Bool :=
  decide (s ≤ c) && decide ((c - s) % 3 = 0) && (decide (c ≥ 3) || decide (s = c))

def checkCase (cc : CaseCert) : Bool :=
  checkSeedClass cc.c0 cc.s0 &&
  checkSeedClass cc.c1 cc.s1 &&
  checkSeedClass cc.c2 cc.s2 &&
  cc.cands.all (checkSeedAllocSums cc.s0 cc.s1 cc.s2) &&
  checkTree cc.profId cc.c0 cc.c1 cc.c2 cc.cands 0 baseConeIneqs cc.t0 &&
  checkTree cc.profId cc.c0 cc.c1 cc.c2 cc.cands 1 baseConeIneqs cc.t1 &&
  checkTree cc.profId cc.c0 cc.c1 cc.c2 cc.cands 2 baseConeIneqs cc.t2 &&
  let l0 := leafCids cc.t0
  let l1 := leafCids cc.t1
  let l2 := leafCids cc.t2
  l0.all fun m0 => l1.all fun m1 => l2.all fun m2 =>
    m0.any fun cid => m1.contains cid && m2.contains cid

/-- Kernel-checked verification of ALL 250 equal-padding cases (5 chunks of 50).
    Zero `native_decide`, zero `sorry`, pure Lean 4 kernel reduction! -/
theorem chunk0_valid : certsChunk0.all checkCase = true := by decide
theorem chunk1_valid : certsChunk1.all checkCase = true := by decide
theorem chunk2_valid : certsChunk2.all checkCase = true := by decide
theorem chunk3_valid : certsChunk3.all checkCase = true := by decide
theorem chunk4_valid : certsChunk4.all checkCase = true := by decide

theorem all_250_valid : allCerts250.all checkCase = true := by
  unfold allCerts250
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨chunk0_valid, chunk1_valid⟩, chunk2_valid⟩, chunk3_valid⟩, chunk4_valid⟩

/-- Lookup a case by `(profId, c0, c1, c2)` inside `allCerts250`. -/
def findCase (profId c0 c1 c2 : Nat) : Option CaseCert :=
  allCerts250.find? fun cc =>
    cc.profId == profId && cc.c0 == c0 && cc.c1 == c1 && cc.c2 == c2

/-- Check that every `(profId ∈ {0,1}, c0..c2 ∈ {1..5})` is present in `allCerts250`. -/
def all250KeysPresent : Bool :=
  ([0, 1] : List Nat).all fun pid =>
    ([1, 2, 3, 4, 5] : List Nat).all fun c0 =>
      ([1, 2, 3, 4, 5] : List Nat).all fun c1 =>
        ([1, 2, 3, 4, 5] : List Nat).all fun c2 =>
          (findCase pid c0 c1 c2).isSome

theorem all250KeysPresent_true : all250KeysPresent = true := by decide

/-! ## Soundness of the Decision-Tree & Farkas Verifier -/

section Soundness

variable {R : Type u} [LinOrdCommRing R]

theorem checkFarkasList_sound
    (active : List (Int × Int × Int)) (fwits : List FarkasWit) (tgts : List (Int × Int × Int))
    (x y z : R) (hz : 0 ≤ z)
    (hact : ∀ l ∈ active, linForm l.1 l.2.1 l.2.2 x y z ≤ 0)
    (hchk : checkFarkasList active fwits tgts = true) :
    ∀ t ∈ tgts, linForm t.1 t.2.1 t.2.2 x y z ≤ 0 := by
  induction fwits generalizing tgts with
  | nil =>
    cases tgts with
    | nil => intro t ht; cases ht
    | cons _ _ => simp [checkFarkasList] at hchk
  | cons fw fws ih =>
    cases tgts with
    | nil => simp [checkFarkasList] at hchk
    | cons tgt tgts =>
      simp only [checkFarkasList, Bool.and_eq_true] at hchk
      intro t ht
      cases ht with
      | head _ =>
        simp only [checkFarkas, Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact farkas_sound fw.M fw.D fw.ws active tgt.1 tgt.2.1 tgt.2.2 x y z hz hchk.1.1 hact hchk.1.2
      | tail _ hmem =>
        exact ih tgts hchk.2 t hmem

theorem baseConeIneqs_hold {x y z : R} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    ∀ l ∈ baseConeIneqs, linForm l.1 l.2.1 l.2.2 x y z ≤ 0 := by
  intro l hl
  simp only [baseConeIneqs, List.mem_cons, List.not_mem_nil, or_false] at hl
  have hz1 : ∀ u : R, zsmul (1 : Int) u = u := fun u => by
    change nsmul 1 u = u; simp [nsmul, zero_add]
  have hzm1 : ∀ u : R, zsmul (-1 : Int) u = -u := fun u => by
    change -(nsmul 1 u) = -u; simp [nsmul, zero_add]
  have hz0 : ∀ u : R, zsmul (0 : Int) u = 0 := fun _ => rfl
  rcases hl with rfl | rfl | rfl
  · -- -x ≤ 0
    simp only [linForm, hzm1, hz0, add_zero]
    exact neg_nonpos_of_nonneg hx
  · -- x - y ≤ 0
    simp only [linForm, hz1, hzm1, hz0, add_zero]
    rw [← sub_eq_add_neg]
    exact sub_nonpos_of_le hxy
  · -- y - z ≤ 0
    simp only [linForm, hz1, hzm1, hz0, zero_add]
    rw [← sub_eq_add_neg]
    exact sub_nonpos_of_le hyz

/-- Walking any checked `DecTree` at `(x, y, z)` reaches a leaf in `leafCids t`
    whose every candidate `cid` satisfies all `efxFormsFor` inequalities! -/
theorem checkTree_sound
    (profId c0 c1 c2 : Nat) (cands : List SeedAlloc) (i : Fin 3)
    (x y z : R) (hz : 0 ≤ z) :
    ∀ (t : DecTree) (active : List (Int × Int × Int)),
      (∀ l ∈ active, linForm l.1 l.2.1 l.2.2 x y z ≤ 0) →
      checkTree profId c0 c1 c2 cands i active t = true →
      ∃ m ∈ leafCids t, ∀ cid ∈ m,
        ∃ sa, cands[cid]? = some sa ∧
          ∀ fm ∈ efxFormsFor profId c0 c1 c2 sa i, linForm fm.1 fm.2.1 fm.2.2 x y z ≤ 0 := by
  intro t
  induction t with
  | leaf entries =>
    intro active hact hchk
    refine ⟨entries.map Prod.fst, List.Mem.head _, ?_⟩
    intro cid hcid
    simp only [List.mem_map] at hcid
    rcases hcid with ⟨⟨cid', fwits⟩, hmem, rfl⟩
    simp only [checkTree, List.all_eq_true] at hchk
    have hent := hchk (cid', fwits) hmem
    cases hget : cands[cid']? with
    | none => simp [hget] at hent
    | some sa =>
      simp only [hget] at hent
      exact ⟨sa, rfl, checkFarkasList_sound active fwits _ x y z hz hact hent⟩
  | split line leC geC ihLe ihGe =>
    intro active hact hchk
    simp only [checkTree, Bool.and_eq_true] at hchk
    cases le_total (linForm line.1 line.2.1 line.2.2 x y z) 0 with
    | inl hle =>
      have hact' : ∀ l ∈ active ++ [line], linForm l.1 l.2.1 l.2.2 x y z ≤ 0 := by
        intro l hl
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h1 | rfl
        · exact hact l h1
        · exact hle
      rcases ihLe (active ++ [line]) hact' hchk.1 with ⟨m, hm, hok⟩
      exact ⟨m, List.mem_append_left _ hm, hok⟩
    | inr hge =>
      have hneg : linForm (-line.1) (-line.2.1) (-line.2.2) x y z ≤ 0 := by
        have hsum : linForm (-line.1) (-line.2.1) (-line.2.2) x y z =
                    -(linForm line.1 line.2.1 line.2.2 x y z) := by
          simp only [linForm, zsmul_neg, neg_add]
        rw [hsum]
        exact neg_nonpos_of_nonneg hge
      have hact' : ∀ l ∈ active ++ [(-line.1, -line.2.1, -line.2.2)], linForm l.1 l.2.1 l.2.2 x y z ≤ 0 := by
        intro l hl
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h1 | rfl
        · exact hact l h1
        · exact hneg
      rcases ihGe (active ++ [(-line.1, -line.2.1, -line.2.2)]) hact' hchk.2 with ⟨m, hm, hok⟩
      exact ⟨m, List.mem_append_right _ hm, hok⟩

/-- Main Certificate Soundness Lemma:
    For any canonical profile `profId ∈ {0, 1}`, any multiplicity class `(c0, c1, c2) ∈ {1..5}^3`,
    and any nonnegative cost matrix `col : Fin 3 → Fin 3 → R` ordered according to `profOrder profId`,
    there exists a seed allocation `sa` in `cc.cands` summing to `(cc.s0, cc.s1, cc.s2)` such that
    EVERY agent `i ∈ {0, 1, 2}` satisfies ALL equal-padding EFX_0 inequalities! -/
theorem exists_valid_seed_alloc
    (profId c0 c1 c2 : Nat)
    (hpid : profId = 0 ∨ profId = 1)
    (hc0 : 1 ≤ c0 ∧ c0 ≤ 5) (hc1 : 1 ≤ c1 ∧ c1 ≤ 5) (hc2 : 1 ≤ c2 ∧ c2 ≤ 5)
    (col : Fin 3 → Fin 3 → R)
    (hnn : ∀ i t, 0 ≤ col i t)
    (hord : ∀ i : Fin 3,
      let o := profOrder profId i.val
      col i o.1 ≤ col i o.2.1 ∧ col i o.2.1 ≤ col i o.2.2) :
    ∃ (cc : CaseCert) (sa : SeedAlloc),
      cc.profId = profId ∧ cc.c0 = c0 ∧ cc.c1 = c1 ∧ cc.c2 = c2 ∧
      checkSeedClass c0 cc.s0 = true ∧
      checkSeedClass c1 cc.s1 = true ∧
      checkSeedClass c2 cc.s2 = true ∧
      checkSeedAllocSums cc.s0 cc.s1 cc.s2 sa = true ∧
      ∀ i : Fin 3,
        let o := profOrder profId i.val
        ∀ fm ∈ efxFormsFor profId c0 c1 c2 sa i,
          linForm fm.1 fm.2.1 fm.2.2 (col i o.1) (col i o.2.1) (col i o.2.2) ≤ 0 := by
  have hsome : (findCase profId c0 c1 c2).isSome = true := by
    have hall := all250KeysPresent_true
    unfold all250KeysPresent at hall
    simp only [List.all_eq_true] at hall
    have hp : profId ∈ ([0, 1] : List Nat) := by rcases hpid with rfl | rfl <;> decide
    have hmem5 : ∀ k : Nat, 1 ≤ k ∧ k ≤ 5 → k ∈ ([1, 2, 3, 4, 5] : List Nat) := by
      intro k ⟨h1, h5⟩
      match k with
      | 1 | 2 | 3 | 4 | 5 => decide
      | 0 | _ + 6 => omega
    have h0 : c0 ∈ ([1, 2, 3, 4, 5] : List Nat) := hmem5 c0 hc0
    have h1 : c1 ∈ ([1, 2, 3, 4, 5] : List Nat) := hmem5 c1 hc1
    have h2 : c2 ∈ ([1, 2, 3, 4, 5] : List Nat) := hmem5 c2 hc2
    exact hall profId hp c0 h0 c1 h1 c2 h2
  cases hfc : findCase profId c0 c1 c2 with
  | none => simp [hfc] at hsome
  | some cc =>
    have hmem : cc ∈ allCerts250 := List.mem_of_find?_eq_some hfc
    have hpred := List.find?_some hfc
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨⟨⟨hpid_eq, hc0_eq⟩, hc1_eq⟩, hc2_eq⟩
    have hvalid : checkCase cc = true := by
      have hall := all_250_valid
      simp only [List.all_eq_true] at hall
      exact hall cc hmem
    unfold checkCase at hvalid
    simp only [Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hsums⟩, ht0⟩, ht1⟩, ht2⟩, hcov⟩
    -- Walk each of the 3 trees!
    have walk := fun (i : Fin 3) (t : DecTree) (ht : checkTree cc.profId cc.c0 cc.c1 cc.c2 cc.cands i baseConeIneqs t = true) => by
      have ho := hord i
      rw [← hpid_eq] at ho
      have hbc := baseConeIneqs_hold (hnn i (profOrder cc.profId i.val).1) ho.1 ho.2
      exact checkTree_sound cc.profId cc.c0 cc.c1 cc.c2 cc.cands i
        (col i (profOrder cc.profId i.val).1)
        (col i (profOrder cc.profId i.val).2.1)
        (col i (profOrder cc.profId i.val).2.2)
        (hnn i (profOrder cc.profId i.val).2.2)
        t baseConeIneqs hbc ht
    rcases walk 0 cc.t0 ht0 with ⟨m0, hm0, hok0⟩
    rcases walk 1 cc.t1 ht1 with ⟨m1, hm1, hok1⟩
    rcases walk 2 cc.t2 ht2 with ⟨m2, hm2, hok2⟩
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcov
    rcases hcov m0 hm0 m1 hm1 m2 hm2 with ⟨cid, hcid0, hcid1, hcid2⟩
    rcases hok0 cid hcid0 with ⟨sa0, hsa0, hf0⟩
    rcases hok1 cid hcid1 with ⟨sa1, hsa1, hf1⟩
    rcases hok2 cid hcid2 with ⟨sa2, hsa2, hf2⟩
    have heq1 : sa1 = sa0 := Option.some.inj (hsa1.symm.trans hsa0)
    have heq2 : sa2 = sa0 := Option.some.inj (hsa2.symm.trans hsa0)
    rw [heq1] at hf1
    rw [heq2] at hf2
    have hmem_get : ∀ {α : Type} (xs : List α) (k : Nat) (v : α), xs[k]? = some v → v ∈ xs := by
      intro α xs
      induction xs with
      | nil => intro k v h; simp at h
      | cons x xs ih =>
        intro k v h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; exact List.Mem.head _
        | succ k =>
          simp only [List.getElem?_cons_succ] at h
          exact List.Mem.tail _ (ih k v h)
    have hsa_mem : sa0 ∈ cc.cands := hmem_get cc.cands cid sa0 hsa0
    simp only [List.all_eq_true] at hsums
    have hsa_sum := hsums sa0 hsa_mem
    refine ⟨cc, sa0, hpid_eq, hc0_eq, hc1_eq, hc2_eq, ?_, ?_, ?_, hsa_sum, ?_⟩
    · rwa [← hc0_eq]
    · rwa [← hc1_eq]
    · rwa [← hc2_eq]
    · intro i
      rw [← hpid_eq, ← hc0_eq, ← hc1_eq, ← hc2_eq]
      match i with
      | ⟨0, _⟩ => exact hf0
      | ⟨1, _⟩ => exact hf1
      | ⟨2, _⟩ => exact hf2

end Soundness

end ThreeTypeChoresEFX
