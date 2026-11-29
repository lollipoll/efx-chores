import ThreeExc.Classification
import ThreeExc.PhysicalItems

namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing
variable {R : Type u} [LinOrdCommRing R]

private theorem restrict_exceptions {m n : Nat} (cost : Agent → Fin m → R)
    (h : HasAtMostThreeExceptions cost) (g : Fin n → Fin m)
    (hg : ∀ a b, g a = g b → a = b) : HasAtMostThreeExceptions (fun i e => cost i (g e)) := by
  classical
  obtain ⟨u,a,b,z,hn,hr⟩ := h
  let pull (o : Option (Fin m)) : Option (Fin n) :=
    if h : ∃ e, some (g e) = o then some h.choose else none
  have hp (o : Option (Fin m)) (e : Fin n) (h : some (g e) = o) : some e = pull o := by
    have hex : ∃ v, some (g v) = o := ⟨e,h⟩
    simp only [pull,dite_eq_left hex]
    exact congrArg some (hg _ _ (Option.some.inj (h.trans hex.choose_spec.symm)))
  exact ⟨u,pull a,pull b,pull z,fun i e => hn i (g e),fun i e ha hb hz =>
    hr i _ (fun h => ha (hp _ _ h)) (fun h => hb (hp _ _ h)) (fun h => hz (hp _ _ h))⟩

private def kindOf {m : Nat} (a b z e : Fin m) : Kind :=
  if e = a then .a else if e = b then .b else if e = z then .z else .bulk

private theorem named_solution {m : Nat} (cost : Agent → Fin (m+1) → R)
    (u : Agent → R) (a b z : Fin (m+1)) (hn : ∀ i e, 0 ≤ cost i e)
    (hr : ∀ i e, e ≠ a → e ≠ b → e ≠ z → cost i e = u i)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (shared : ∀ (i j : Agent) (e : Fin (m+1)), i ≠ j →
      (∀ v, cost i e ≤ cost i v) → (∀ v, cost j e ≤ cost j v) → ∃ alloc, IsEFX0 cost alloc) :
    ∃ alloc, IsEFX0 cost alloc := by
  classical
  let item := get3 (a,b,z)
  let kind := kindOf a b z
  let p (i : Agent) : Row R := fun e => match e with
    | .bulk => u i | .a => cost i a | .b => cost i b | .z => cost i z
  have hi (t : Agent) (e : Fin (m+1)) : kind e = special t ↔ e = item t := by
    rcases three_cases t with rfl|rfl|rfl <;> simp [kind,kindOf,special,item,get3] <;> grind
  have hc (i : Agent) (e : Fin (m+1)) : cost i e = p i (kind e) := by
    by_cases ha : e = a
    · simp [kind,kindOf,ha,p]
    by_cases hb : e = b
    · simp [kind,kindOf,hb,p,Ne.symm hab]
    by_cases hz : e = z
    · simp [kind,kindOf,hz,p,Ne.symm haz,Ne.symm hbz]
    simpa only [kind,kindOf,ha,hb,hz,ite_false,p] using hr i e ha hb hz
  by_cases hreg : ∃ e, kind e = .bulk
  · obtain ⟨bulkItem,hbulk⟩ := hreg
    have existsItem (c : Kind) : ∃ e, kind e = c := by
      cases c with
      | bulk => exact ⟨_,hbulk⟩
      | a => exact ⟨_,(hi 0 _).mpr rfl⟩
      | b => exact ⟨_,(hi 1 _).mpr rfl⟩
      | z => exact ⟨_,(hi 2 _).mpr rfl⟩
    have hnn (i : Agent) (c : Kind) : 0 ≤ p i c := by
      obtain ⟨e,rfl⟩ := existsItem c
      rw [← hc]; exact hn ..
    have minima (i : Agent) := exists_min_fin (cost i)
    let low (i : Agent) := (minima i).choose
    let f (i : Agent) := kind (low i)
    have min_cost (i : Agent) (e : Fin (m+1)) := (minima i).choose_spec e
    have hm (i : Agent) (c : Kind) : p i (f i) ≤ p i c := by
      obtain ⟨e,rfl⟩ := existsItem c
      change p i (kind (low i)) ≤ _
      rw [← hc,← hc]
      exact min_cost i e
    have equal (i j : Agent) (hne : i ≠ j) (heq : f i = f j) : ∃ alloc, IsEFX0 cost alloc := by
      apply shared i j (low i) hne (min_cost i)
      intro e
      rw [hc j (low i),hc j e]
      change p j (f i) ≤ _
      rw [heq]; exact hm ..
    by_cases h01 : f 0 = f 1
    · exact equal 0 1 (by decide) h01
    by_cases h02 : f 0 = f 2
    · exact equal 0 2 (by decide) h02
    by_cases h12 : f 1 = f 2
    · exact equal 1 2 (by decide) h12
    have heq : cost = fun i e => p i (kind e) := funext (fun i => funext (hc i))
    rw [heq]
    exact distinct_minima_solution kind item hi p hnn f hm h01 h02 h12
  · apply three_agents_three_chore_types_efx0
    let ty (e : Fin (m+1)) : Agent := if e = a then 0 else if e = b then 1 else 2
    refine ⟨fun i t => cost i (item t),ty,fun i t => hn i _,?_⟩
    intro i e
    have h : e = a ∨ e = b ∨ e = z := by
      have h := fun he => hreg (Exists.intro e he)
      dsimp only [kind,kindOf] at h
      grind
    rcases h with rfl|rfl|rfl <;> simp [ty,item,get3,Ne.symm hab,Ne.symm haz,Ne.symm hbz]

/-- Complete strong EFX for arbitrary nonnegative physical costs with at most three exceptions. -/
theorem three_agents_three_exceptions_efx0 {R : Type u} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) (h : HasAtMostThreeExceptions cost) :
    ∃ alloc : Fin m → Fin 3, IsEFX0 cost alloc := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0,fun _ _ e => Fin.elim0 e⟩
  | succ m ih =>
    have shared (i j : Agent) (e : Fin (m+1)) (hne : i ≠ j)
        (hi : ∀ v, cost i e ≤ cost i v) (hj : ∀ v, cost j e ≤ cost j v) :
        ∃ alloc, IsEFX0 cost alloc := by
      have hn : ∀ i v, 0 ≤ cost i v := by obtain ⟨_,_,_,_,nn,_⟩ := h; exact nn
      apply shared_cheapest_insertion_any cost hn i j hne e hi hj
      apply ih
      apply restrict_exceptions cost h
      intro a b he
      apply Fin.ext
      have hh := congrArg Fin.val he
      split at hh <;> split at hh <;> simp only [Fin.val_castSucc,Fin.val_succ] at hh <;> omega
    obtain ⟨u,oa,ob,oz,hn,hr⟩ := h
    have two (v w : Option (Fin (m+1)))
        (reg : ∀ i e, some e ≠ v → some e ≠ w → cost i e = u i) :
        ∃ alloc, IsEFX0 cost alloc :=
      three_agents_three_chore_types_efx0 cost (two_exceptions_three_types cost u v w hn reg)
    cases oa with
    | none => exact two ob oz (fun i e => hr i e (by simp))
    | some a =>
      cases ob with
      | none => exact two (some a) oz (fun i e ha => hr i e ha (by simp))
      | some b =>
        cases oz with
        | none => exact two (some a) (some b) (fun i e ha hb => hr i e ha hb (by simp))
        | some z =>
          by_cases hab : a = b
          · subst b; exact two (some a) (some z) (fun i e ha => hr i e ha ha)
          by_cases haz : a = z
          · subst z; exact two (some a) (some b) (fun i e ha hb => hr i e ha hb ha)
          by_cases hbz : b = z
          · subst z; exact two (some a) (some b) (fun i e ha hb => hr i e ha hb hb)
          exact named_solution cost u a b z hn (by simpa using hr) hab haz hbz shared

#print axioms three_agents_three_exceptions_efx0
end ThreeExc
