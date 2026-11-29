import ThreeExc.Realization
namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing

private def perms : List (Triple Agent) :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

private def inv (v : Triple Agent) (i : Agent) : Agent :=
  if v.1 = i then 0 else if v.2.1 = i then 1 else 2

private theorem inverse_checked : perms.all (fun v => agents.all fun i =>
    inv v (get3 v i) == i && get3 v (inv v i) == i) = true := by decide

private theorem inverse_spec {v : Triple Agent} (hv : v ∈ perms) (i : Agent) :
    inv v (get3 v i) = i ∧ get3 v (inv v i) = i := by
  simpa using List.all_eq_true.mp (List.all_eq_true.mp inverse_checked v hv) i (mem_agents i)

private def rename (f : Agent → Agent) : Kind → Kind
  | .bulk => .bulk | .a => special (f 0) | .b => special (f 1) | .z => special (f 2)

private theorem rename_special (f : Agent → Agent) (t : Agent) :
    rename f (special t) = special (f t) := by
  rcases three_cases t with rfl|rfl|rfl <;> rfl

private theorem rename_inverse (f g : Agent → Agent) (h : ∀ i, f (g i) = i) (c : Kind) :
    rename f (rename g c) = c := by
  cases c <;> first | rfl | exact (rename_special ..).trans (congrArg special (h _))

private def minAt (mixed : Bool) (i : Agent) := if mixed && i == 2 then Kind.bulk else special i

private def labels (first second third : Kind) : Bool :=
  perms.any fun v => perms.any fun w => [false,true].any fun mix =>
    agents.all fun i => get3 (first,second,third) (get3 v i) == rename (get3 w) (minAt mix i)

private theorem labels_complete (first second third : Kind) :
    first ≠ second → first ≠ third → second ≠ third → labels first second third = true := by
  cases first <;> cases second <;> cases third <;> decide

/-- Relabel the agents and the individually named exceptions, solve in either normal form,
    then obtain an allocation on the original physical indices. -/
theorem distinct_minima_solution {R : Type u} [LinOrdCommRing R] {m : Nat}
    (kind : Fin m → Kind) (item : Agent → Fin m) (hi : ∀ t e, kind e = special t ↔ e = item t)
    (p : Agent → Row R) (hn : ∀ i e, 0 ≤ p i e)
    (f : Agent → Kind) (hm : ∀ i e, p i (f i) ≤ p i e)
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    ∃ alloc, IsEFX0 (fun i e => p i (kind e)) alloc := by
  obtain ⟨v,hv,hv'⟩ := List.any_eq_true.mp (labels_complete _ _ _ h01 h02 h12)
  obtain ⟨w,hw,hw'⟩ := List.any_eq_true.mp hv'
  obtain ⟨mix,_,horient⟩ := List.any_eq_true.mp hw'
  let ap := get3 v
  let ep := get3 w
  let canon := rename (inv w) ∘ kind
  let items := item ∘ ep
  let prices' (i : Agent) (c : Kind) := p (ap i) (rename ep c)
  have natural (i : Agent) : f (ap i) = rename ep (minAt mix i) := by
    have hh := List.all_eq_true.mp horient _ (mem_agents i)
    change (get3 (tab3 f) (ap i) == _) = true at hh
    simpa only [get_tab,beq_iff_eq] using hh
  have hi' (t : Agent) (e : Fin m) : canon e = special t ↔ e = items t := by
    have h := hi (ep t) e
    constructor
    · intro he
      have hh := congrArg (rename ep) he
      change rename ep (rename (inv w) (kind e)) = rename ep (special t) at hh
      rw [rename_inverse _ _ (fun j => (inverse_spec hw j).2),rename_special] at hh
      exact h.mp hh
    · intro he
      change rename (inv w) (kind e) = _
      rw [h.mpr he,rename_special,(inverse_spec hw t).1]
  have hmin (i : Agent) (c : Kind) : prices' i (minAt mix i) ≤ prices' i c := by
    dsimp only [prices']
    rw [← natural]
    exact hm ..
  have hsol : ∃ s : Seed, size s = countType (tag canon) 0 ∧ Fair s prices' := by
    cases mix with
    | false => exact solve_personal _ _ (fun i e => hn ..) hmin
    | true =>
      apply solve_mixed _ _ (fun i e => hn ..)
      intro i e
      rcases three_cases i with rfl|rfl|rfl <;> exact hmin _ _
  obtain ⟨s,hs,hf⟩ := hsol
  obtain ⟨alloc,halloc⟩ := realize canon items hi' prices' s hs hf
  have heq (i : Agent) (e : Fin m) : prices' i (canon e) = p (ap i) (kind e) := by
    dsimp only [prices',canon,Function.comp_apply]
    rw [rename_inverse _ _ (fun j => (inverse_spec hw j).2)]
  simp only [heq] at halloc
  exact ⟨_,efx0_transport_agents (fun i e => p i (kind e)) ap (inv v)
    (fun i => (inverse_spec hv i).1) (fun i => (inverse_spec hv i).2) alloc halloc⟩

end ThreeExc
