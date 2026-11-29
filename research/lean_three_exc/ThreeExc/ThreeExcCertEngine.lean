import ThreeExc.ThreeExcCertData

namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing

def fits (d : Domain) (s : Seed) : Bool :=
  size s == d.base && (!d.mixed || (owner s 0 != 2 && owner s 1 != 2))

def rayOK (d : Domain) (s : Seed) : Bool :=
  owner s 2 != 2 || (cnt s 2 == 0 && d.pad == 0)

def identityOK (ws : List Form) (f : Form) (w : Witness) : Bool :=
  let (m, slack, weights) := w
  m > 0 && weights.length == ws.length &&
    sumWeightedTriples weights ws == (m*f.1,m*f.2.1,m*f.2.2+slack)

def cover (ws : List Form) : List Form → List Witness → Bool
  | [], [] => true
  | f::fs, w::rest => identityOK ws f w && cover ws fs rest
  | _, _ => false

def checkTree (d : Domain) (i : Agent) (ws : List Form) : Tree → Bool
  | .leaf cs => cs.all fun (s,w) =>
      fits d s && (!(d.mixed && d.small == 0 && i == 2) || rayOK d s) &&
        cover ws (margins d s i) w
  | .node f l r => checkTree d i (ws ++ [f]) l && checkTree d i (ws ++ [negF f]) r

def leaves : Tree → List (List Seed)
  | .leaf cs => [cs.map Prod.fst]
  | .node _ l r => leaves l ++ leaves r

def checkEntry (entry : Entry) : Bool :=
  let (d,ts) := entry
  (agents.all fun i => checkTree d i (walls d i) (get3 ts i)) &&
    ((leaves ts.1).all fun a => (leaves ts.2.1).all fun b =>
      (leaves ts.2.2).all fun c => a.any fun s => b.contains s && c.contains s)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem certificates_checked : certificates.all checkEntry = true := by decide

private def rowLeaves (e : Entry) := agents.map (fun i => leaves (get3 e.2 i))

/-- Count distinct allocations once per domain and count leaves separately in each row. -/
theorem certificate_census :
    certificates.length = 21 ∧
    (certificates.map fun e => ((rowLeaves e).flatten.flatten.eraseDups).length).sum = 41 ∧
    (certificates.map fun e => ((rowLeaves e).map List.length).sum).sum = 86 ∧
    ((certificates.flatMap rowLeaves).map List.length).max? = some 4 ∧
    certificates.all (fun e => !e.1.mixed || (leaves e.2.2.2).length == 1) = true := by
  decide

theorem mem_agents (i : Agent) : i ∈ agents := by
  match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => decide +revert
theorem mem_kinds (e : Kind) : e ∈ kinds := by cases e <;> decide

variable {R : Type u} [LinOrdCommRing R]

private theorem eval_plus (x y u : R) (a b : Form) :
    evalF x y u (plusF a b) = evalF x y u a + evalF x y u b :=
  linForm_add ..

private theorem eval_neg (x y u : R) (a : Form) :
    evalF x y u (negF a) = - evalF x y u a := by
  simp only [evalF, negF, linForm, zsmul_neg]
  grind

theorem eval_total (x y u : R) (s : Seed) (p : Kind → Form) (j : Agent) :
    evalF x y u (totalF s p j) = total s (fun e => evalF x y u (p e)) j := by
  have hh (i : Agent) (f : Form) : evalF x y u (if owner s i = j then f else (0,0,0)) =
      held s j i (evalF x y u f) := by
    unfold held
    split <;> first | rfl | exact linForm_zero ..
  simp only [totalF, eval_plus, hh, total]
  rw [show evalF x y u (timesF (cnt s j) (p .bulk)) =
      nsmul (cnt s j) (evalF x y u (p .bulk)) from (linForm_nsmul ..).symm]

private theorem cover_sound (x y u : R) (hu : 0 ≤ u) (ws : List Form)
    (hw : ∀ f ∈ ws, evalF x y u f ≤ 0) (fs : List Form) (proofs : List Witness)
    (hc : cover ws fs proofs = true) : ∀ f ∈ fs, evalF x y u f ≤ 0 := by
  induction fs generalizing proofs with
  | nil => simp
  | cons f fs ih =>
    cases proofs with
    | nil => contradiction
    | cons w rest =>
      obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp hc
      simp only [identityOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact farkas_sound w.1 w.2.1 w.2.2 ws _ _ _ x y u hu h.1.1 hw h.2
      · exact ih rest ht _ hmem

private theorem tree_sound (d : Domain) (i : Agent) (x y u : R) (hu : 0 ≤ u)
    (tr : Tree) (ws : List Form) (hw : ∀ f ∈ ws, evalF x y u f ≤ 0)
    (hc : checkTree d i ws tr = true) :
    ∃ ss ∈ leaves tr, ∀ s ∈ ss, fits d s = true ∧
      ((d.mixed && d.small == 0 && i == 2) = true → rayOK d s = true) ∧
      RowFair s (fun e => evalF x y u (prices d i e)) i (d.virtual s i) := by
  induction tr generalizing ws with
  | node f l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    have extend (a : Form) (h : evalF x y u a ≤ 0) : ∀ f ∈ ws ++ [a], evalF x y u f ≤ 0 := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hw g hg
      · simpa [List.mem_singleton.mp hg] using h
    rcases le_total (evalF x y u f) 0 with h | h
    · obtain ⟨ss,hm,hs⟩ := ihl (ws ++ [f]) (extend f h) hl
      exact ⟨ss,List.mem_append_left _ hm,hs⟩
    · have hn : evalF x y u (negF f) ≤ 0 := by rw [eval_neg]; exact neg_nonpos_of_nonneg h
      obtain ⟨ss,hm,hs⟩ := ihr (ws ++ [negF f]) (extend _ hn) hr
      exact ⟨ss,List.mem_append_right _ hm,hs⟩
  | leaf cs =>
    refine ⟨cs.map Prod.fst,by simp [leaves],?_⟩
    intro s hs
    obtain ⟨⟨s',w⟩,hm,rfl⟩ := List.mem_map.mp hs
    have h := List.all_eq_true.mp hc _ hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.1,fun hh => h.1.2.resolve_left (by simp [hh]),?_⟩
    intro j e he
    have hf : margin s' (prices d i) i j e ∈ margins d s' i :=
      List.mem_flatMap.mpr ⟨j, mem_agents j, List.mem_map.mpr
        ⟨e,List.mem_filter.mpr ⟨mem_kinds e,he⟩,rfl⟩⟩
    have hh := cover_sound x y u hu ws hw _ w h.2 _ hf
    simp only [margin,eval_plus,eval_neg,eval_total] at hh
    grind

structure SeedResult (d : Domain) (p : Agent → Row R) (s : Seed) : Prop where
  valid : fits d s = true
  ray : d.mixed && d.small == 0 → rayOK d s = true
  fair : ∀ i, RowFair s (p i) i (d.virtual s i)

theorem exists_valid_3exc_seed (entry : Entry) (hm : entry ∈ certificates)
    (x y u : Agent → R) (hu : ∀ i, 0 ≤ u i)
    (hw : ∀ i f, f ∈ walls entry.1 i → evalF (x i) (y i) (u i) f ≤ 0) :
    ∃ s, SeedResult entry.1 (fun i e => evalF (x i) (y i) (u i) (prices entry.1 i e)) s := by
  obtain ⟨d,ts⟩ := entry
  obtain ⟨ht,hmasks⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certificates_checked _ hm)
  have hrow (i : Agent) := tree_sound d i (x i) (y i) (u i) (hu i) (get3 ts i) _
    (hw i) (List.all_eq_true.mp ht _ (mem_agents i))
  obtain ⟨a,ha,hA⟩ := hrow 0
  obtain ⟨b,hb,hB⟩ := hrow 1
  obtain ⟨c,hc,hC⟩ := hrow 2
  have hx := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hmasks _ ha) _ hb) _ hc
  obtain ⟨s,hs,hbc⟩ := List.any_eq_true.mp hx
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hbc
  obtain ⟨_,hRay,h2⟩ := hC s hbc.2
  refine ⟨s,(hA s hs).1,fun h => hRay (by simpa using h),?_⟩
  intro i
  match i with
  | ⟨0,_⟩ => exact (hA s hs).2.2
  | ⟨1,_⟩ => exact (hB s hbc.1).2.2
  | ⟨2,_⟩ => exact h2

end ThreeExc
