import ThreeExc.CanonicalSolve
import ThreeTypeChoresEFX.MainTheorem

namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing
variable {R : Type u} [LinOrdCommRing R] {m : Nat}

def tag (kind : Fin m → Kind) (e : Fin m) : Agent := if kind e = .bulk then 0 else 1

private theorem spike (e0 : Fin m) (v : R) :
    finSum (fun e => if e = e0 then v else 0) = v := by
  rw [finSum_eq_add_erase _ e0]
  simp (config := {contextual := true}) [finSum_zero,add_zero]

/-- Realize a split of bulk counts and three singleton owners on the original item indices. -/
theorem realize (kind : Fin m → Kind) (item : Agent → Fin m)
    (hi : ∀ t e, kind e = special t ↔ e = item t)
    (p : Agent → Row R) (s : Seed) (hk : size s = countType (tag kind) 0)
    (hf : Fair s p) : ∃ alloc, IsEFX0 (fun i e => p i (kind e)) alloc := by
  let z (i t : Agent) := if t = 0 then cnt s i else if i = 2 then countType (tag kind) t else 0
  have hsum (t : Agent) : z 0 t + z 1 t + z 2 t = countType (tag kind) t := by
    rcases three_cases t with rfl|rfl|rfl
    · exact hk
    · simp +decide [z]
    · simp +decide [z]
  let base := allocFromCounts (tag kind) z
  let alloc (e : Fin m) := match kind e with
    | .bulk => base e | .a => owner s 0 | .b => owner s 1 | .z => owner s 2
  let col (i t : Agent) := if t = 0 then p i .bulk else 0
  have sum (i j : Agent) :
      bundleCost (fun r e => p r (kind e)) alloc i j = total s (p i) j := by
    let reg (e : Fin m) := if base e = j then col i (tag kind e) else 0
    let sing (t : Agent) (e : Fin m) := if e = item t then held s j t (p i (special t)) else 0
    have heq (e : Fin m) :
        (if alloc e = j then p i (kind e) else 0) = reg e + sing 0 e + sing 1 e + sing 2 e := by
      simp only [reg,sing,← hi,show special 0 = .a from rfl,show special 1 = .b from rfl,
        show special 2 = .z from rfl,alloc,tag,col,held]
      have allk (k : Kind) : k = .bulk ∨ k = .a ∨ k = .b ∨ k = .z := by cases k <;> simp
      rcases allk (kind e) with h|h|h|h <;> simp +decide [h,add_zero,zero_add]
    have hb : finSum reg = nsmul (cnt s j) (p i .bulk) := by
      change bundleCost (fun a e => col a (tag kind e)) (allocFromCounts (tag kind) z) i j = _
      rw [bundleCost_allocFromCounts col (tag kind) z hsum]
      simp +decide [col,z,nsmul_zero,add_zero]
    change finSum _ = _
    rw [finSum_congr heq,finSum_add,finSum_add,finSum_add,hb]
    simp only [sing,spike]
    rfl
  refine ⟨alloc,?_⟩
  intro i j e he
  rw [sum,sum]
  apply hf i j (kind e)
  cases h : kind e with
  | bulk =>
    have hp := allocFromCounts_pos (tag kind) z hsum e i (by simpa [alloc,h,base] using he)
    simpa [has,z,tag,h] using hp
  | a | b | z => simpa [has] using (show _ from (by simpa [alloc,h] using he : owner s _ = i))

end ThreeExc
