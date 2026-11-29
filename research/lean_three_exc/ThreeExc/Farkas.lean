import ThreeTypeChoresEFX.OrderedRing

namespace ThreeExc

open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing

/-- A positive multiple of the bulk price rules out a branch whose walls
    all evaluate to nonpositive values. The bulk price must be positive
    for this test. Weak implication certificates use the imported farkas_sound. -/
theorem farkas_infeas_sound {R : Type u} [LinOrdCommRing R]
    (walls : List (Int × Int × Int)) (weights : List Nat) (d : Nat)
    (x y bulk : R) (hd : 0 < d) (hbulk : 0 < bulk)
    (hwalls : ∀ l ∈ walls, linForm l.1 l.2.1 l.2.2 x y bulk ≤ 0)
    (hcert : sumWeightedTriples weights walls = (0, 0, Int.ofNat d)) : False := by
  have hsum := sumWeightedTriples_nonpos weights walls x y bulk hwalls
  rw [hcert] at hsum
  change 0 + 0 + nsmul d bulk ≤ 0 at hsum
  rw [zero_add, zero_add] at hsum
  exact not_le_of_lt (nsmul_pos hd hbulk) hsum

end ThreeExc
