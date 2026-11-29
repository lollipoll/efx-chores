import ThreeExc.ThreeExcCertEngine
import ThreeExc.ThreeExcReductions
import ThreeExc.BoundedShift

namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing
variable {R : Type u} [LinOrdCommRing R]

private theorem domain_keys :
    (∀ r : Fin 3, (⟨false,0,0,r.val,3⟩ : Domain) ∈ certificates.map Prod.fst) ∧
    (∀ (t g : Fin 2) (r : Fin 3) (s : Bool), (s = true → t.val = 1) →
      (⟨true,t.val,g.val,r.val,if s then 2 else 0⟩ : Domain) ∈ certificates.map Prod.fst) := by
  decide

def row (mixed : Bool) (i : Agent) (x y u : R) (n : Nat) : Row R
  | .bulk => u
  | .a => if i = 0 then 0 else if i = 1 ∨ !mixed then x else u
  | .b => if i = 1 then 0 else if i = 0 then x else if mixed then u else y
  | .z => if i = 2 ∧ !mixed then 0 else y + nsmul n u

private theorem eval_prices (d : Domain) (i : Agent) (x y u : R) :
    (fun e => evalF x y u (prices d i e)) = row d.mixed i x y u d.shift := by
  funext e
  rcases d with ⟨mix,t,g,r,sm⟩
  cases mix <;> rcases three_cases i with h|h|h <;> subst i <;> cases e <;>
    simp +decide [row,prices,evalF,linForm,zsmul,nsmul,add_zero,zero_add]

private theorem seed_at (d : Domain) (hd : d ∈ certificates.map Prod.fst)
    (x y u : Agent → R) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, 0 ≤ u i)
    (hlo : d.mixed → d.shift = 0 → u 2 ≤ y 2)
    (hsmall : ∀ i : Agent, d.small = i.val → y i ≤ u i) (h2 : d.mixed → x 2 = 0) :
    ∃ s, SeedResult d (fun i => row d.mixed i (x i) (y i) (u i) d.shift) s := by
  obtain ⟨⟨d',ts⟩,hm,rfl⟩ := List.mem_map.mp hd
  obtain ⟨s,hs⟩ := exists_valid_3exc_seed (d',ts) hm x y u hu (by
    intro i f hf
    change f ∈ walls d' i at hf
    simp only [walls,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with ((rfl|rfl)|hm)|hm
    · change -(0 + x i) + 0 + 0 ≤ 0
      grind
    · split
      · change 0 + -(0 + y i) + (0 + u i) ≤ 0
        grind
      · change 0 + -(0 + y i) + 0 ≤ 0
        grind
    · split at hm <;> simp_all only [List.mem_singleton,List.not_mem_nil]
      subst f
      change 0 + (0 + y i) + -(0 + u i) ≤ 0
      grind
    · split at hm <;> simp_all only [List.mem_singleton,List.not_mem_nil]
      subst f
      simp [evalF,linForm,zsmul,nsmul,zero_add,add_zero]
      grind)
  exact ⟨s,hs.valid,hs.ray,fun i => by simpa only [eval_prices] using hs.fair i⟩

theorem personal_seed (k : Nat) (x y u : Agent → R)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, 0 ≤ u i) :
    ∃ s : Seed, size s = k ∧ Fair s (fun i => row false i (x i) (y i) (u i) 0) := by
  let d : Domain := ⟨false,0,0,k%3,3⟩
  obtain ⟨s,h⟩ := seed_at d (domain_keys.1 ⟨_,Nat.mod_lt _ (by decide)⟩) x y u hx hy hu
    (by simp [d]) (by intro i hi; change 3 = i.val at hi; omega) (by simp [d])
  have hc : size s = k%3 := by simpa [fits,d,Domain.base] using h.valid
  refine ⟨liftSeed s (k/3) 0,by rw [lift_size,hc]; omega,?_⟩
  intro i
  have hf := equal_and_shift_lift_efx0 s _ i (k/3) 0 _ (hu i) (h.fair i)
    (fun _ => rfl) (by omega)
  have eqp (p : Row R) : liftPrice p 0 = p := by
    funext e; cases e <;> simp [liftPrice,nsmul,add_zero]
  rwa [eqp] at hf

/-- Only the chosen small row needs an upper bound. The shift stays in original price units. -/
theorem mixed_seed (k t : Nat) (x y u : Agent → R) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, 0 ≤ u i) (h2 : x 2 = 0)
    (hk : 2*t < k) (hlo : t = 0 → u 2 ≤ y 2)
    (small : Bool) (hs : y (if small then 2 else 0) ≤ u (if small then 2 else 0))
    (hst : small = true → 0 < t) :
    ∃ s : Seed, size s = k ∧ owner s 0 ≠ 2 ∧ owner s 1 ≠ 2 ∧
      Fair s (fun i => row true i (x i) (y i) (u i) t) := by
  let g := (k-2*t)/3
  let r := (k-2*t)%3
  let T := min t 1
  let G := min g 1
  let d : Domain := ⟨true,T,G,r,if small then 2 else 0⟩
  have hd := domain_keys.2 (⟨T,by dsimp [T]; omega⟩) (⟨G,by dsimp [G]; omega⟩)
    (⟨r,Nat.mod_lt _ (by decide)⟩) small (by dsimp [T]; grind)
  obtain ⟨s,h⟩ := seed_at d hd x y u hx hy hu (fun _ h => hlo (by change min t 1 = 0 at h; omega))
    (by intro i hi; cases small <;> simp_all [d] <;> grind [Fin.ext]) (fun _ => h2)
  have hf := h.valid
  simp only [fits,d,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hf
  let S := liftSeed s (g-G) (t-T)
  refine ⟨S,?_,hf.2.1,hf.2.2,?_⟩
  · change size (liftSeed ..) = _
    rw [lift_size,hf.1]
    dsimp [d,Domain.base,T,G,g,r]
    omega
  intro i
  let p := row true i (x i) (y i) (u i) T
  have heqp : liftPrice p (t-T) = row true i (x i) (y i) (u i) t := by
    funext e
    cases e <;> simp [liftPrice,p,row]
    have ht : T + (t-T) = t := by dsimp [T]; omega
    rw [← ht,add_nsmul]
    grind
  have hh := equal_and_shift_lift_efx0 s p i (g-G) (t-T) (d.virtual s i) (hu i) (h.fair i)
    (by intro h; have hg : G=1 := by dsimp [G] at *; omega
        simp [d,Domain.virtual,hg])
    (by intro h ho; have ht : T=1 := by dsimp [T] at *; omega
        simp [d,Domain.virtual,ht,ho])
  by_cases hz : i = 2 ∧ u 2 = 0 ∧ small = false
  · obtain ⟨rfl,hu2,rfl⟩ := hz
    apply zero_bulk_ray_efx0 S _ _ hu2 hf.2.1 hf.2.2
    · have hr := h.ray (by rfl)
      simp only [rayOK,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hr
      rcases hr with ho | ⟨hc,hg⟩
      · exact Or.inl ho
      · by_cases ho : owner s 2 = 2
        · right
          simp only [S,lift_count,hc,ho,ite_true,Nat.add_zero,Nat.zero_add]
          change min g 1 = 0 at hg
          omega
        · exact Or.inl ho
    · intro e; cases e <;> simp [row,hu2,nsmul_zero,add_zero] <;> grind
  · simpa only [heqp] using hh

end ThreeExc
