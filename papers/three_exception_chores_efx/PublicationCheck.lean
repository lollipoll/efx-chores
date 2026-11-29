import ThreeExc

namespace PublicationCheck
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing

/-- A list of at most three physical items can be named by the three slots
    used in the formalization, even when there are fewer than three chores. -/
private theorem name_exceptions {α : Type} (xs : List α) (h : xs.length ≤ 3) :
    ∃ a b z : Option α, ∀ e ∈ xs, some e = a ∨ some e = b ∨ some e = z := by
  match xs with
  | [] => exact ⟨none, none, none, by simp⟩
  | [a] => exact ⟨some a, none, none, by simp⟩
  | [a, b] => exact ⟨some a, some b, none, by simp⟩
  | [a, b, z] => exact ⟨some a, some b, some z, by simp⟩
  | _ :: _ :: _ :: _ :: _ => simp at h

/-- Public reading of the theorem. Every physical item has one owner. Omit g
    explicitly from the owner's sum and keep every item in the rival's sum. -/
theorem literal_item_deletion {R : Type} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) (bulk : Fin 3 → R) (exceptions : List (Fin m))
    (hsize : exceptions.length ≤ 3) (hn : ∀ i e, 0 ≤ cost i e)
    (hbulk : ∀ i e, e ∉ exceptions → cost i e = bulk i) :
    ∃ owner : Fin m → Fin 3, ∀ (i j : Fin 3) (g : Fin m), owner g = i →
      finSum (fun e => if owner e = i ∧ e ≠ g then cost i e else 0) ≤
      finSum (fun e => if owner e = j then cost i e else 0) := by
  obtain ⟨a, b, z, hnames⟩ := name_exceptions exceptions hsize
  have h : ThreeExc.HasAtMostThreeExceptions cost := by
    refine ⟨bulk, a, b, z, hn, ?_⟩
    intro i e ha hb hz
    apply hbulk i e
    intro he
    exact (hnames e he).elim ha (fun h' => h'.elim hb hz)
  obtain ⟨owner, fair⟩ := ThreeExc.three_agents_three_exceptions_efx0 cost h
  refine ⟨owner, ?_⟩
  intro i j g hg
  let ownItem := fun e => if owner e = i then cost i e else 0
  have split := finSum_eq_add_erase ownItem g
  have removed : finSum (fun e => if e = g then 0 else ownItem e) =
      finSum (fun e => if owner e = i ∧ e ≠ g then cost i e else 0) := by
    apply finSum_congr
    intro e
    by_cases he : e = g <;> simp [he, ownItem]
  have hgCost : ownItem g = cost i g := by simp [ownItem, hg]
  rw [hgCost, removed, add_comm] at split
  have hfair := fair i j g hg
  change finSum ownItem - cost i g ≤ _ at hfair
  rwa [split, add_sub_cancel] at hfair

#print axioms literal_item_deletion
end PublicationCheck
