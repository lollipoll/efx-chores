import ThreeExc.Canonical
namespace ThreeExc
open ThreeTypeChoresEFX ThreeTypeChoresEFX.LinOrdCommRing
variable {R : Type u} [LinOrdCommRing R]

def swap (i : Agent) : Agent := get3 (1,0,2) i
def swapKind : Kind → Kind | .a => .b | .b => .a | e => e
@[simp] theorem swap_twice (i : Agent) : swap (swap i) = i := by
  rcases three_cases i with h|h|h <;> subst i <;> rfl

def mirror (s : Seed) : Seed :=
  ((cnt s 1,cnt s 0,cnt s 2),tab3 (fun e => swap (owner s (swap e))))

private theorem mirror_cnt (s : Seed) (i : Agent) : cnt (mirror s) i = cnt s (swap i) := by
  rcases three_cases i with h|h|h <;> subst i <;> rfl
private theorem mirror_owner (s : Seed) (e : Agent) : owner (mirror s) e = swap (owner s (swap e)) :=
  get_tab ..
private theorem swap_eq (a b : Agent) : swap a = b ↔ a = swap b :=
  ⟨fun h => by rw [← h,swap_twice],fun h => by rw [h,swap_twice]⟩

@[simp] private theorem swap0 : swap 0 = 1 := rfl
@[simp] private theorem swap1 : swap 1 = 0 := rfl
@[simp] private theorem swap2 : swap 2 = 2 := rfl

private theorem mirror_fair (s : Seed) (p : Agent → Row R)
    (h : Fair s (fun i e => p (swap i) (swapKind e))) : Fair (mirror s) p := by
  have ht (i j : Agent) : total (mirror s) (p i) j =
      total s (fun e => p i (swapKind e)) (swap j) := by
    simp only [total,held,mirror_cnt,mirror_owner,swap_eq,swapKind,swap0,swap1,swap2]
    change (_ + (if owner s 1 = _ then _ else _) + (if owner s 0 = _ then _ else _) + _) = _
    grind
  intro i j e he
  have hs : has s (swap i) (swapKind e) := by
    cases e <;> simpa [has,mirror_cnt,mirror_owner,swapKind,swap_eq] using he
  have hh := h (swap i) (swap j) (swapKind e) (by simpa using hs)
  rw [ht,ht]
  cases e <;> simpa only [swap_twice,swapKind] using hh

private theorem mixed_seed_any (k t : Nat) (x y u : Agent → R) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, 0 ≤ u i) (h2 : x 2 = 0)
    (hk : 2*t < k) (hlo : t = 0 → u 2 ≤ y 2)
    (small : Agent) (hs : y small < u small) :
    ∃ s : Seed, size s = k ∧ owner s 0 ≠ 2 ∧ owner s 1 ≠ 2 ∧
      Fair s (fun i => row true i (x i) (y i) (u i) t) := by
  rcases three_cases small with rfl|rfl|rfl
  · exact mixed_seed k t x y u hx hy hu h2 hk hlo false (le_of_lt hs) (by simp)
  · obtain ⟨s,hk',ha,hb,hf⟩ := mixed_seed k t (x ∘ swap) (y ∘ swap) (u ∘ swap)
      (fun i => hx _) (fun i => hy _) (fun i => hu _) h2 hk hlo false (le_of_lt hs) (by simp)
    refine ⟨mirror s,?_,?_,?_,mirror_fair s _ ?_⟩
    · change s.1.2.1 + s.1.1 + s.1.2.2 = k
      simpa only [size,Nat.add_comm s.1.1 s.1.2.1] using hk'
    · rw [mirror_owner,ne_eq,swap_eq]; exact hb
    · rw [mirror_owner,ne_eq,swap_eq]; exact ha
    · intro i
      have eqp : (fun e => row true (swap i) (x (swap i)) (y (swap i)) (u (swap i)) t (swapKind e)) =
          row true i ((x ∘ swap) i) ((y ∘ swap) i) ((u ∘ swap) i) t := by
        funext e
        rcases three_cases i with hi|hi|hi <;> subst i <;> cases e <;> rfl
      dsimp only
      rw [eqp]
      exact hf i
  · exact mixed_seed k t x y u hx hy hu h2 hk hlo true (le_of_lt hs)
      (fun _ => by by_cases ht : t = 0; exact (not_le_of_lt hs (hlo ht)).elim; omega)

theorem solve_personal (k : Nat) (p : Agent → Row R) (hn : ∀ i e, 0 ≤ p i e)
    (hm : ∀ i e, p i (special i) ≤ p i e) : ∃ s : Seed, size s = k ∧ Fair s p := by
  let x := get3 (p 0 .b,p 1 .a,p 2 .a)
  let y := get3 (p 0 .z,p 1 .z,p 2 .b)
  let u := fun i => p i .bulk
  have hx (i : Agent) : 0 ≤ x i := by rcases three_cases i with rfl|rfl|rfl <;> exact hn _ _
  have hy (i : Agent) : 0 ≤ y i := by rcases three_cases i with rfl|rfl|rfl <;> exact hn _ _
  obtain ⟨s,hk,h⟩ := personal_seed k x y u hx hy (fun _ => hn _ _)
  refine ⟨s,hk,fun i => personal_min_lowering s (p i) i i (hn ..) (hm i) ?_⟩
  have eqp : lower (p i) i = row false i (x i) (y i) (u i) 0 := by
    funext e
    rcases three_cases i with rfl|rfl|rfl <;> cases e <;>
      simp +decide [row,lower,get3,x,y,u,nsmul,add_zero]
  rw [eqp]; exact h i

def mixedLower (p : Agent → Row R) (i : Agent) : Row R :=
  if i = 2 then lowerAB (p i) else lower (p i) i

theorem solve_mixed (k : Nat) (p : Agent → Row R) (hn : ∀ i e, 0 ≤ p i e)
    (hm : ∀ i e, p i (if i = 2 then .bulk else special i) ≤ p i e) :
    ∃ s : Seed, size s = k ∧ Fair s p := by
  let x := get3 (p 0 .b,p 1 .a,0)
  let u := fun i => p i .bulk
  let z := fun i => p i .z
  have hx (i : Agent) : 0 ≤ x i := by
    rcases three_cases i with rfl|rfl|rfl <;> first | exact hn _ _ | exact le_refl _
  have nn (i : Agent) (e : Kind) : 0 ≤ mixedLower p i e := by
    rcases three_cases i with rfl|rfl|rfl <;> cases e <;>
      simp +decide [mixedLower,lowerAB,lower] <;> first | exact hn _ _ | exact le_refl _
  suffices h : ∃ s : Seed, size s = k ∧ owner s 0 ≠ 2 ∧ owner s 1 ≠ 2 ∧ Fair s (mixedLower p) by
    obtain ⟨s,hk,ha,hb,h⟩ := h
    refine ⟨s,hk,?_⟩
    intro i
    rcases three_cases i with rfl|rfl|rfl
    · exact personal_min_lowering s _ 0 0 (hn ..) (hm 0) (h 0)
    · exact personal_min_lowering s _ 1 1 (hn ..) (hm 1) (h 1)
    · exact agent2_restoration s _ ha hb (hm 2 .a) (hm 2 .b) (h 2)
  rcases expensive_or_bounded_shift k u z (fun _ => hn _ _) (fun _ => hn _ _) with hexp | ⟨t,hk,hy,i,_,hs⟩
  · apply expensive_singleton_efx0 k _ nn rfl rfl
    intro i
    rcases three_cases i with rfl|rfl|rfl <;> exact hexp _
  · let y := fun i => z i - nsmul t (u i)
    have hlo (ht : t = 0) : u 2 ≤ y 2 := by simpa [y,ht,nsmul,sub_zero,u,z] using hm 2 .z
    obtain ⟨s,hk',ha,hb,h⟩ := mixed_seed_any k t x y u hx hy (fun _ => hn _ _) rfl hk hlo i hs
    refine ⟨s,hk',ha,hb,fun j => ?_⟩
    have eqp : mixedLower p j = row true j (x j) (y j) (u j) t := by
      funext e
      rcases three_cases j with rfl|rfl|rfl <;> cases e <;>
        simp +decide [mixedLower,lowerAB,lower,get3,row,x,y,u,z,sub_add_cancel]
    rw [eqp]; exact h j

end ThreeExc
