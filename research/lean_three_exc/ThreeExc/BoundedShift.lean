import ThreeTypeChoresEFX.OrderedRing

namespace ThreeExc

open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing

private theorem exists_failing_successor {P : Nat → Prop} {n : Nat}
    (h0 : P 0) (hn : ¬ P n) : ∃ t, t < n ∧ P t ∧ ¬ P (t + 1) := by
  induction n with
  | zero => exact (hn h0).elim
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n, Nat.lt_succ_self n, h, hn⟩
    · obtain ⟨t, ht, hp, hnext⟩ := ih h
      exact ⟨t, Nat.lt_trans ht (Nat.lt_succ_self n), hp, hnext⟩

/-- For k bulk chores, either every row meets the expensive-singleton cutoff,
    or a common shift leaves at least one bulk chore and nonnegative residuals.
    A row with positive bulk price witnesses a residual strictly below one bulk.
    The search is bounded by the number of physical chores. -/
theorem expensive_or_bounded_shift {R : Type u} [LinOrdCommRing R]
    (k : Nat) (bulk price : Fin 3 → R)
    (hbulk : ∀ i, 0 ≤ bulk i) (hprice : ∀ i, 0 ≤ price i) :
    (∀ i, nsmul ((k + 1) / 2) (bulk i) ≤ price i) ∨
    ∃ t : Nat, 2 * t < k ∧
      (∀ i, 0 ≤ price i - nsmul t (bulk i)) ∧
      ∃ i, 0 < bulk i ∧ price i - nsmul t (bulk i) < bulk i := by
  let P (j : Nat) := ∀ i, nsmul j (bulk i) ≤ price i
  by_cases hexp : P ((k + 1) / 2)
  · exact Or.inl hexp
  · right
    obtain ⟨t, ht, hpass, hfail⟩ := exists_failing_successor (P := P) hprice hexp
    have hrow : ∃ i, ¬ nsmul (t + 1) (bulk i) ≤ price i := by
      exact Classical.not_forall.mp hfail
    obtain ⟨i, hi⟩ := hrow
    have hpos : 0 < bulk i := by
      apply lt_of_not_le
      intro h
      have heq := le_antisymm h (hbulk i)
      rw [heq, nsmul_zero] at hi
      exact hi (hprice i)
    have hsmall : price i < nsmul t (bulk i) + bulk i := lt_of_not_le hi
    have hres := add_lt_add_right hsmall (-(nsmul t (bulk i)))
    rw [add_comm (nsmul t (bulk i)) (bulk i), add_neg_cancel_right] at hres
    exact ⟨t, by omega, fun j => sub_nonneg_of_le (hpass j), i, hpos,
      by rwa [sub_eq_add_neg]⟩

end ThreeExc
