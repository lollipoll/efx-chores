/-
  ThreeTypeChoresEFX/OrderedRing.lean
  Zero-dependency algebraic abstraction of a linearly ordered commutative ring
  (satisfied by Z, Q, and R) plus exact homogeneous Farkas certificate soundness.
-/

namespace ThreeTypeChoresEFX

/-- Minimal typeclass for a linearly ordered commutative ring with `0 < 1`
    (covers `Int`, `Rat`, and `Real` uniformly with zero Mathlib dependencies). -/
class LinOrdCommRing (R : Type u) extends Add R, Sub R, Neg R, Mul R, Zero R, One R, LE R, LT R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : R}, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_lt_one : (0 : R) < 1

namespace LinOrdCommRing

variable {R : Type u} [LinOrdCommRing R]

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : R) : -a + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem add_neg_cancel_right (a b : R) : a + b + (-b) = a := by
  rw [add_assoc, add_neg_cancel, add_zero]

theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => -a + x) h
  simpa [neg_add_cancel_left] using h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_zero : -(0 : R) = 0 := by
  apply add_left_cancel (a := (0 : R))
  rw [add_neg_cancel, add_zero]

theorem neg_neg (a : R) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, neg_add_cancel]

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel]
  symm
  calc
    (a + b) + (-a + -b) = a + (b + (-b + -a)) := by rw [add_assoc, add_comm (-a) (-b)]
    _ = a + ((b + -b) + -a) := by rw [← add_assoc b (-b) (-a)]
    _ = a + (0 + -a) := by rw [add_neg_cancel]
    _ = a + -a := by rw [zero_add]
    _ = 0 := add_neg_cancel a

theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_neg_cancel_right]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

theorem add_nonpos {a b : R} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

theorem le_of_add_le_add_left {a b c : R} (h : a + b ≤ a + c) : b ≤ c := by
  have h1 := add_le_add_left h (-a)
  rwa [neg_add_cancel_left, neg_add_cancel_left] at h1

theorem le_of_add_le_add_right {a b c : R} (h : a + c ≤ b + c) : a ≤ b := by
  rw [add_comm a c, add_comm b c] at h
  exact le_of_add_le_add_left h

theorem sub_nonneg_of_le {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  rw [sub_eq_add_neg]
  have h1 := add_le_add_right h (-b)
  rwa [add_neg_cancel] at h1

theorem sub_nonpos_of_le {a b : R} (h : a ≤ b) : a - b ≤ 0 := by
  rw [sub_eq_add_neg]
  have h1 := add_le_add_right h (-b)
  rwa [add_neg_cancel] at h1

theorem le_of_sub_nonpos {a b : R} (h : a - b ≤ 0) : a ≤ b := by
  have h1 := add_le_add_right h b
  rwa [sub_add_cancel, zero_add] at h1

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b
  rwa [zero_add, sub_add_cancel] at h1

theorem neg_nonpos_of_nonneg {a : R} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := add_le_add_right h (-a)
  rwa [zero_add, add_neg_cancel] at h1

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have hr : (-a + -b) + b = -a := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rwa [hl, hr] at h1

theorem sub_le_sub {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add h1 (neg_le_neg h2)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : a < b) : ¬ b ≤ a :=
  ((lt_iff_le_not_le a b).mp h).2

theorem lt_of_not_le {a b : R} (h : ¬ b ≤ a) : a < b := by
  rw [lt_iff_le_not_le]
  refine ⟨?_, h⟩
  cases le_total a b with
  | inl h1 => exact h1
  | inr h2 => exact absurd h2 h

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  exact ⟨add_le_add_left h.1 c, fun hcb => h.2 (le_of_add_le_add_left hcb)⟩

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : (0 : R) < 0 + b := by rwa [zero_add]
  exact lt_of_lt_of_le h1 (add_le_add_right (le_of_lt ha) b)

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a ≤ a + b := by
    have := add_le_add_left hb a
    rwa [add_zero] at this
  exact lt_of_lt_of_le ha h1

/-- Natural-number scalar multiplication on `R`. -/
def nsmul : Nat → R → R
  | 0, _ => 0
  | n + 1, x => nsmul n x + x

/-- Integer scalar multiplication on `R`. -/
def zsmul : Int → R → R
  | Int.ofNat n, x => nsmul n x
  | Int.negSucc n, x => -(nsmul (n + 1) x)

theorem nsmul_zero (n : Nat) : nsmul n (0 : R) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nsmul, ih, add_zero]

theorem nsmul_add (n : Nat) (x y : R) : nsmul n (x + y) = nsmul n x + nsmul n y := by
  induction n with
  | zero => simp [nsmul, zero_add]
  | succ n ih =>
    simp only [nsmul, ih]
    calc
      (nsmul n x + nsmul n y) + (x + y)
          = nsmul n x + (nsmul n y + (x + y)) := add_assoc _ _ _
      _ = nsmul n x + ((x + nsmul n y) + y) := by rw [← add_assoc (nsmul n y) x y, add_comm (nsmul n y) x]
      _ = nsmul n x + (x + (nsmul n y + y)) := by rw [add_assoc x (nsmul n y) y]
      _ = (nsmul n x + x) + (nsmul n y + y) := by rw [← add_assoc]

theorem add_nsmul (m n : Nat) (x : R) : nsmul (m + n) x = nsmul m x + nsmul n x := by
  induction n with
  | zero => simp [nsmul, add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [nsmul, ih, add_assoc]

theorem mul_nsmul (m n : Nat) (x : R) : nsmul (m * n) x = nsmul m (nsmul n x) := by
  induction m with
  | zero => simp [nsmul]
  | succ m ih =>
    rw [Nat.succ_mul, add_nsmul, ih]
    rfl

theorem nsmul_nonneg (n : Nat) {x : R} (hx : 0 ≤ x) : 0 ≤ nsmul n x := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg ih hx

theorem nsmul_nonpos (n : Nat) {x : R} (hx : x ≤ 0) : nsmul n x ≤ 0 := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonpos ih hx

theorem nsmul_pos {n : Nat} (hn : 0 < n) {x : R} (hx : 0 < x) : 0 < nsmul n x := by
  cases n with
  | zero => cases hn
  | succ k =>
    simp only [nsmul]
    rw [add_comm]
    exact add_pos_of_pos_of_nonneg hx (nsmul_nonneg k (le_of_lt hx))

theorem nonpos_of_nsmul_nonpos {n : Nat} (hn : 0 < n) {x : R} (h : nsmul n x ≤ 0) : x ≤ 0 := by
  cases le_total x 0 with
  | inl hx => exact hx
  | inr hx =>
    cases le_total 0 x with
    | inl _ =>
      by_cases h0 : x ≤ 0
      · exact h0
      · have hpos : 0 < x := lt_of_not_le h0
        have hnp := nsmul_pos hn hpos
        exact absurd h (not_le_of_lt hnp)
    | inr h2 => exact h2

theorem zsmul_ofNat (n : Nat) (x : R) : zsmul (Int.ofNat n) x = nsmul n x := rfl

theorem zsmul_neg (k : Int) (x : R) : zsmul (-k) x = -(zsmul k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [zsmul, nsmul, neg_zero]
    | succ m => rfl
  | negSucc m =>
    have h : -(Int.negSucc m) = Int.ofNat (m + 1) := rfl
    rw [h, zsmul_ofNat]
    change nsmul (m + 1) x = -(-(nsmul (m + 1) x))
    rw [neg_neg]

theorem zsmul_add_left (a b : Int) (x : R) : zsmul (a + b) x = zsmul a x + zsmul b x := by
  suffices hsub : ∀ m n : Nat, zsmul (Int.ofNat m - Int.ofNat n) x = nsmul m x - nsmul n x by
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        change nsmul (m + n) x = nsmul m x + nsmul n x
        exact add_nsmul m n x
      | negSucc n =>
        have eq1 : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [eq1, hsub m (n + 1), sub_eq_add_neg]
        rfl
    | negSucc m =>
      cases b with
      | ofNat n =>
        have eq1 : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [eq1, hsub n (m + 1), sub_eq_add_neg, add_comm]
        rfl
      | negSucc n =>
        have eq1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
          simp only [Int.negSucc_eq]; omega
        rw [eq1]
        change -(nsmul (m + n + 2) x) = -(nsmul (m + 1) x) + -(nsmul (n + 1) x)
        have h2 : m + n + 2 = (m + 1) + (n + 1) := by omega
        rw [h2, add_nsmul, neg_add]
  intro m n
  by_cases hmn : n ≤ m
  · have hk : ∃ k, m = n + k := ⟨m - n, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have eq1 : Int.ofNat (n + k) - Int.ofNat n = Int.ofNat k := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [eq1, zsmul_ofNat, add_nsmul, add_comm (nsmul n x) (nsmul k x), add_sub_cancel]
  · have hk : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have eq1 : Int.ofNat m - Int.ofNat (m + (k + 1)) = Int.negSucc k := by
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
    rw [eq1]
    change -(nsmul (k + 1) x) = nsmul m x - nsmul (m + (k + 1)) x
    rw [add_nsmul m (k + 1) x, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem zsmul_sub_left (a b : Int) (x : R) : zsmul (a - b) x = zsmul a x - zsmul b x := by
  have eq1 : a - b = a + (-b) := by omega
  rw [eq1, zsmul_add_left, zsmul_neg, sub_eq_add_neg]

theorem zsmul_add_right (k : Int) (x y : R) : zsmul k (x + y) = zsmul k x + zsmul k y := by
  cases k with
  | ofNat n => exact nsmul_add n x y
  | negSucc n =>
    change -(nsmul (n + 1) (x + y)) = -(nsmul (n + 1) x) + -(nsmul (n + 1) y)
    rw [nsmul_add, neg_add]

theorem nsmul_zsmul (m : Nat) (k : Int) (x : R) :
    nsmul m (zsmul k x) = zsmul (Int.ofNat m * k) x := by
  induction m with
  | zero =>
    simp [nsmul, zsmul]
  | succ m ih =>
    simp only [nsmul, ih]
    have hmul : Int.ofNat (m + 1) * k = Int.ofNat m * k + k := by
      have : Int.ofNat (m + 1) = Int.ofNat m + 1 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [this, Int.add_mul, Int.one_mul]
    rw [hmul, zsmul_add_left]

/-- Homogeneous linear form `a*x + b*y + c*z` with integer coefficients. -/
def linForm (a b c : Int) (x y z : R) : R :=
  zsmul a x + zsmul b y + zsmul c z

theorem linForm_add (a1 b1 c1 a2 b2 c2 : Int) (x y z : R) :
    linForm (a1 + a2) (b1 + b2) (c1 + c2) x y z =
      linForm a1 b1 c1 x y z + linForm a2 b2 c2 x y z := by
  simp only [linForm, zsmul_add_left]
  calc
    (zsmul a1 x + zsmul a2 x) + (zsmul b1 y + zsmul b2 y) + (zsmul c1 z + zsmul c2 z)
        = (zsmul a1 x + zsmul b1 y) + (zsmul a2 x + zsmul b2 y) + (zsmul c1 z + zsmul c2 z) := by
            have h1 : (zsmul a1 x + zsmul a2 x) + (zsmul b1 y + zsmul b2 y) =
                      (zsmul a1 x + zsmul b1 y) + (zsmul a2 x + zsmul b2 y) := by
              rw [add_assoc, ← add_assoc (zsmul a2 x), add_comm (zsmul a2 x) (zsmul b1 y),
                  add_assoc (zsmul b1 y), ← add_assoc]
            rw [h1]
    _ = ((zsmul a1 x + zsmul b1 y) + zsmul c1 z) + ((zsmul a2 x + zsmul b2 y) + zsmul c2 z) := by
            rw [add_assoc, ← add_assoc (zsmul a2 x + zsmul b2 y),
                add_comm (zsmul a2 x + zsmul b2 y) (zsmul c1 z),
                add_assoc (zsmul c1 z), ← add_assoc]

theorem linForm_nsmul (w : Nat) (a b c : Int) (x y z : R) :
    nsmul w (linForm a b c x y z) =
      linForm (Int.ofNat w * a) (Int.ofNat w * b) (Int.ofNat w * c) x y z := by
  simp only [linForm, nsmul_add, nsmul_zsmul]

theorem linForm_zero (x y z : R) : linForm 0 0 0 x y z = 0 := by
  simp [linForm, zsmul, nsmul, add_zero]

/-- Weighted sum of integer triples `∑ w_k * (a_k, b_k, c_k)`. -/
def sumWeightedTriples : List Nat → List (Int × Int × Int) → (Int × Int × Int)
  | [], _ => (0, 0, 0)
  | _, [] => (0, 0, 0)
  | w :: ws, (a, b, c) :: ls =>
    let (sa, sb, sc) := sumWeightedTriples ws ls
    (Int.ofNat w * a + sa, Int.ofNat w * b + sb, Int.ofNat w * c + sc)

/-- Core soundness lemma for homogeneous nonnegative integer linear combinations:
    if every triple in `ls` evaluates to `≤ 0`, then any `Nat`-weighted combination
    also evaluates to `≤ 0`. -/
theorem sumWeightedTriples_nonpos
    (ws : List Nat) (ls : List (Int × Int × Int)) (x y z : R)
    (hle : ∀ l ∈ ls, linForm l.1 l.2.1 l.2.2 x y z ≤ 0) :
    let (sa, sb, sc) := sumWeightedTriples ws ls
    linForm sa sb sc x y z ≤ 0 := by
  induction ws generalizing ls with
  | nil =>
    simp [sumWeightedTriples, linForm_zero, le_refl]
  | cons w ws ih =>
    cases ls with
    | nil =>
      simp [sumWeightedTriples, linForm_zero, le_refl]
    | cons l ls =>
      rcases l with ⟨a, b, c⟩
      simp only [sumWeightedTriples]
      have hhead : linForm a b c x y z ≤ 0 := hle (a, b, c) (List.Mem.head _)
      have htail := ih ls (fun l' hl' => hle l' (List.Mem.tail _ hl'))
      rcases hst : sumWeightedTriples ws ls with ⟨sa, sb, sc⟩
      rw [hst] at htail
      dsimp only
      rw [linForm_add, ← linForm_nsmul]
      exact add_nonpos (nsmul_nonpos w hhead) htail

/-- Homogeneous Farkas Implication Soundness (zero division, valid in every `LinOrdCommRing`):
    If `0 ≤ z`, every active inequality in `ls` holds (`≤ 0`), `M > 0`, and
    `sumWeightedTriples ws ls = (M*ta, M*tb, M*tc + D)`, then `ta*x + tb*y + tc*z ≤ 0`. -/
theorem farkas_sound
    (M D : Nat) (ws : List Nat) (ls : List (Int × Int × Int))
    (ta tb tc : Int) (x y z : R)
    (hz : 0 ≤ z)
    (hM : 0 < M)
    (hle : ∀ l ∈ ls, linForm l.1 l.2.1 l.2.2 x y z ≤ 0)
    (heq : sumWeightedTriples ws ls = (Int.ofNat M * ta, Int.ofNat M * tb, Int.ofNat M * tc + Int.ofNat D)) :
    linForm ta tb tc x y z ≤ 0 := by
  have hsum := sumWeightedTriples_nonpos ws ls x y z hle
  rw [heq] at hsum
  dsimp only at hsum
  have hsplit : linForm (Int.ofNat M * ta) (Int.ofNat M * tb) (Int.ofNat M * tc + Int.ofNat D) x y z =
      nsmul M (linForm ta tb tc x y z) + nsmul D z := by
    rw [linForm_nsmul]
    simp only [linForm, zsmul_add_left, zsmul_ofNat, add_assoc]
  rw [hsplit] at hsum
  have hDz : 0 ≤ nsmul D z := nsmul_nonneg D hz
  have hMle : nsmul M (linForm ta tb tc x y z) ≤ 0 := by
    have h1 := add_le_add_left hDz (nsmul M (linForm ta tb tc x y z))
    rw [add_zero] at h1
    exact le_trans h1 hsum
  exact nonpos_of_nsmul_nonpos hM hMle

end LinOrdCommRing

/-- Concrete instance for `Int` (demonstrating non-vacuousness). -/
instance : LinOrdCommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  lt_iff_le_not_le := fun a b => by omega
  add_le_add_left := fun h c => by omega
  mul_nonneg := fun ha hb => Int.mul_nonneg ha hb
  zero_lt_one := by omega

end ThreeTypeChoresEFX
