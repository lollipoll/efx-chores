import ThreeTypeChoresEFX.Defs

namespace ThreeExc

open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing

/-- All but at most three physical chores have the same column of agent costs. -/
def HasAtMostThreeExceptions {R : Type u} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) : Prop :=
  ∃ (bulk : Fin 3 → R) (a b z : Option (Fin m)),
    (∀ i e, 0 ≤ cost i e) ∧
    (∀ i e, some e ≠ a → some e ≠ b → some e ≠ z → cost i e = bulk i)

/-- With at most two exceptional physical chores the locked three-type
    theorem applies. The named items can coincide or be absent, and the
    supplied bulk column can be arbitrary when there are no bulk copies. -/
theorem two_exceptions_three_types {R : Type u} [LinOrdCommRing R] {m : Nat}
    (cost : Fin 3 → Fin m → R) (bulk : Fin 3 → R) (a b : Option (Fin m))
    (hnn : ∀ i e, 0 ≤ cost i e)
    (hregular : ∀ i e, some e ≠ a → some e ≠ b → cost i e = bulk i) :
    HasAtMostThreeTypes cost := by
  classical
  let value (i : Fin 3) (item : Option (Fin m)) := item.elim 0 (cost i)
  have hvalue (i : Fin 3) (item : Option (Fin m)) : 0 ≤ value i item := by
    cases item with
    | none => exact le_refl 0
    | some e => exact hnn i e
  let col (i t : Fin 3) := if t = 0 then value i a else if t = 1 then value i b
    else if 0 ≤ bulk i then bulk i else 0
  let ty (e : Fin m) : Fin 3 := if some e = a then 0 else if some e = b then 1 else 2
  refine ⟨col, ty, ?_, ?_⟩
  · intro i t
    dsimp only [col]
    split
    · exact hvalue i a
    split
    · exact hvalue i b
    split
    · assumption
    · exact le_refl 0
  · intro i e
    by_cases ha : some e = a
    · subst a
      simp [ty, col, value]
    by_cases hb : some e = b
    · subst b
      simp [ty, col, value, ha]
    have he := hregular i e ha hb
    have hbulk : 0 ≤ bulk i := he ▸ hnn i e
    simpa [ty, col, ha, hb, hbulk] using he

end ThreeExc
