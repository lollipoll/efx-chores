import ThreeExc

open ThreeTypeChoresEFX

/-- The public result must apply to an arbitrary physical cost matrix with
    at most three exceptional items. This check states the input hypothesis
    directly so strengthening the extension's predicate would break it. -/
example {R : Type u} [LinOrdCommRing R] {m : Nat} (cost : Fin 3 → Fin m → R)
    (bulk : Fin 3 → R) (a b z : Option (Fin m))
    (hnn : ∀ i e, 0 ≤ cost i e)
    (hregular : ∀ i e, some e ≠ a → some e ≠ b → some e ≠ z → cost i e = bulk i) :
    ∃ alloc : Fin m → Fin 3, IsEFX0 cost alloc :=
  ThreeExc.three_agents_three_exceptions_efx0 cost ⟨bulk, a, b, z, hnn, hregular⟩

#print axioms ThreeExc.three_agents_three_exceptions_efx0
