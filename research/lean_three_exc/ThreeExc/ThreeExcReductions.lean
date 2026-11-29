import ThreeExc.ThreeExcLifts

namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing
variable {R : Type u} [LinOrdCommRing R]

def special (t : Agent) : Kind := get3 (.a,.b,.z) t
def lower (p : Row R) (t : Agent) : Row R := fun e => if e = special t then 0 else p e

private theorem restored_total (p : Row R) (t : Agent) (s : Seed) (j : Agent) :
    total s p j = total s (lower p t) j + held s j t (p (special t)) := by
  match t with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ =>
    simp [total,lower,special,get3,held]
    grind

/-- Restoring one physically single cheapest chore, including when its lowered price is zero. -/
theorem personal_min_lowering (s : Seed) (p : Row R) (i t : Agent)
    (hn : 0 ≤ p (special t)) (hm : ∀ e, p (special t) ≤ p e)
    (hf : RowFair s (lower p t) i) : RowFair s p i := by
  intro j e he
  rw [restored_total p t s i,restored_total p t s j]
  have hj : 0 ≤ held s j t (p (special t)) := by unfold held; split <;> grind
  by_cases ho : owner s t = i
  · have hs : has s i (special t) := by
      match t with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simpa [special,get3,has] using ho
    have h := hf j (special t) (by simpa using hs)
    simp [lower,sub_zero] at h
    simp only [held,ho,ite_true]
    have := hm e
    unfold held at hj
    grind
  · have h := hf j e he
    have hl : lower p t e ≤ p e := by unfold lower; split <;> grind
    simp only [held,ho,ite_false] at *
    grind

def lowerAB (p : Row R) : Row R
  | .a | .b => p .bulk
  | e => p e

theorem agent2_restoration (s : Seed) (p : Row R)
    (ha : owner s 0 ≠ 2) (hb : owner s 1 ≠ 2)
    (hA : p .bulk ≤ p .a) (hB : p .bulk ≤ p .b)
    (h : RowFair s (lowerAB p) 2) : RowFair s p 2 := by
  intro j e he
  have hl (k : Agent) : total s (lowerAB p) k ≤ total s p k := by
    simp only [total,lowerAB,held]
    grind
  have ho : total s (lowerAB p) 2 = total s p 2 := by simp [total,lowerAB,held,ha,hb]
  have hp : lowerAB p e = p e := by cases e <;> simp_all [has,lowerAB]
  have hh := h j e he
  rw [ho,hp] at hh
  exact le_trans hh (hl j)

theorem zero_bulk_ray_efx0 (s : Seed) (p : Row R) (hn : ∀ e, 0 ≤ p e)
    (hu : p .bulk = 0) (ha : owner s 0 ≠ 2) (hb : owner s 1 ≠ 2)
    (hz : owner s 2 ≠ 2 ∨ cnt s 2 = 0) : RowFair s p 2 := by
  intro j e he
  apply le_trans _ (total_nonneg s p hn j)
  cases e <;> simp_all [has,total,held,nsmul_zero,sub_zero,sub_self,add_zero,zero_add]
  all_goals grind

theorem three_cases (i : Agent) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => decide +revert

local macro "checkSingleton" : tactic => `(tactic|
  (intro i j e he
   rcases three_cases i with hi|hi|hi <;> subst i <;> rcases three_cases j with hj|hj|hj <;> subst j <;> cases e <;>
     simp +decide [has,total,owner,cnt,get3,held,nsmul,zero_add,add_zero] at he ⊢ <;>
     grind))

/-- The parity constructions keep both A and B away from agent two. -/
theorem expensive_singleton_efx0 (k : Nat) (p : Agent → Row R)
    (hn : ∀ i e, 0 ≤ p i e) (hA : p 0 .a = 0) (hB : p 1 .b = 0)
    (hexp : ∀ i, nsmul ((k+1)/2) (p i .bulk) ≤ p i .z) :
    ∃ s : Seed, size s = k ∧ owner s 0 ≠ 2 ∧ owner s 1 ≠ 2 ∧ Fair s p := by
  let q := k/2
  have solve (l r : Nat) (a b : Agent) (hk : l+r=k) (ha : a ≠ 2) (hb : b ≠ 2)
      (hrows : ∀ i, RowFair ((l,r,0),a,b,2) (p i) i) :
      ∃ s : Seed, size s = k ∧ owner s 0 ≠ 2 ∧ owner s 1 ≠ 2 ∧ Fair s p :=
    ⟨((l,r,0),a,b,2),hk,ha,hb,hrows⟩
  have nq (i : Agent) := nsmul_nonneg q (hn i .bulk)
  by_cases even : k%2=0
  · have cut : (k+1)/2=q := by dsimp [q]; omega
    apply solve q q 0 1 (by dsimp [q]; omega) (by decide) (by decide)
    have bound (i : Agent) : nsmul q (p i .bulk) ≤ p i .z := by simpa only [cut] using hexp i
    checkSingleton
  · have cut : (k+1)/2=q+1 := by dsimp [q]; omega
    have bound (i : Agent) : nsmul q (p i .bulk) + p i .bulk ≤ p i .z := by simpa only [cut,nsmul] using hexp i
    have sum : q+1+q=k := by dsimp [q]; omega
    have sum' : q+(q+1)=k := by omega
    by_cases hv : p 0 .bulk ≤ p 0 .b
    · apply solve (q+1) q 0 1 sum (by decide) (by decide)
      checkSingleton
    · by_cases hw : p 1 .bulk ≤ p 1 .a
      · apply solve q (q+1) 0 1 sum' (by decide) (by decide)
        checkSingleton
      · apply solve q (q+1) 0 0 sum' (by decide) (by decide)
        checkSingleton

end ThreeExc
