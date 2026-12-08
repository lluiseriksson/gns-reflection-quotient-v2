/-
  GNSQuotientCore.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-2TBRDN2DE598KSXD (v2):
  "The Quotient That Is Not the Identity: Arbitrary-Depth Degenerate Reflection Pairings,
   Transfer-Operator Null-Space Invariance, and Exact Isometric GNS Reconstruction"

  Module 1: Exact Complex Rationals CQ = Q[i], Finite Sums, Abstract Hermitian PSD Forms,
  Cauchy-Schwarz Inequality, Radical-Isotropic Equivalence, Abstract Symmetric Shift
  Null-Space Invariance, and Certified Direct GNS Quotient Inner-Product Construction.

  Author: Lluis Eriksson
  License: MIT
  Axioms: strictly within [propext, Classical.choice, Quot.sound]; 0 sorry, 0 native_decide.
-/
import Init.Grind

namespace GNSQuotient

/-! ## Section 1: Exact Rational Order Helpers -/

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem rat_sq_pos_of_ne_zero {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have hneg : 0 < -x := by grind
    have hmul : 0 < (-x) * (-x) := Rat.mul_pos hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem rat_inv_pos {x : Rat} (hx : 0 < x) : 0 < 1 / x := by
  by_cases h : 0 < 1 / x
  · exact h
  · have hneg : 0 ≤ -(1 / x) := by grind
    have hmul : 0 ≤ x * (-(1 / x)) := Rat.mul_nonneg (by grind) hneg
    have h1 : x * (-(1 / x)) = -1 := by grind
    grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hi : 0 < 1 / b := rat_inv_pos hb
  have hm : 0 ≤ a * (1 / b) := Rat.mul_nonneg ha (by grind)
  have heq : a / b = a * (1 / b) := by grind
  grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hi : 0 < 1 / b := rat_inv_pos hb
  have hm : 0 < a * (1 / b) := Rat.mul_pos ha hi
  have heq : a / b = a * (1 / b) := by grind
  grind

theorem rat_pow_pos {x : Rat} (hx : 0 < x) (k : Nat) : 0 < x ^ k := by
  induction k with
  | zero =>
    have h0 : x ^ 0 = 1 := by grind
    grind
  | succ k ih =>
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Rat.mul_pos ih hx

theorem rat_nat_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; decide
    · have h1 : (0 : Rat) < (m : Rat) := ih (by omega)
      have h2 : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
      grind

/-! ## Section 2: Exact Complex Rationals `CQ = Q[i]` -/

@[ext]
structure CQ where
  re : Rat
  im : Rat
  deriving DecidableEq

namespace CQ

def zero : CQ := ⟨0, 0⟩
def one : CQ := ⟨1, 0⟩
def ofRat (r : Rat) : CQ := ⟨r, 0⟩
def add (z w : CQ) : CQ := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : CQ) : CQ := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : CQ) : CQ := ⟨-z.re, -z.im⟩
def mul (z w : CQ) : CQ := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : CQ) : CQ := ⟨z.re, -z.im⟩
def normSq (z : CQ) : Rat := z.re * z.re + z.im * z.im
def smulR (r : Rat) (z : CQ) : CQ := ⟨r * z.re, r * z.im⟩

instance : Zero CQ := ⟨zero⟩
instance : One CQ := ⟨one⟩
instance : Add CQ := ⟨add⟩
instance : Sub CQ := ⟨sub⟩
instance : Neg CQ := ⟨neg⟩
instance : Mul CQ := ⟨mul⟩

@[simp] theorem zero_re : (0 : CQ).re = 0 := rfl
@[simp] theorem zero_im : (0 : CQ).im = 0 := rfl
@[simp] theorem one_re : (1 : CQ).re = 1 := rfl
@[simp] theorem one_im : (1 : CQ).im = 0 := rfl
@[simp] theorem ofRat_re (r : Rat) : (ofRat r).re = r := rfl
@[simp] theorem ofRat_im (r : Rat) : (ofRat r).im = 0 := rfl
@[simp] theorem add_re (z w : CQ) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : CQ) : (z + w).im = z.im + w.im := rfl
@[simp] theorem sub_re (z w : CQ) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : CQ) : (z - w).im = z.im - w.im := rfl
@[simp] theorem neg_re (z : CQ) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : CQ) : (-z).im = -z.im := rfl
@[simp] theorem mul_re (z w : CQ) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : CQ) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : CQ) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : CQ) : (conj z).im = -z.im := rfl
@[simp] theorem smulR_re (r : Rat) (z : CQ) : (smulR r z).re = r * z.re := rfl
@[simp] theorem smulR_im (r : Rat) (z : CQ) : (smulR r z).im = r * z.im := rfl

theorem add_comm (z w : CQ) : z + w = w + z := by ext <;> simp <;> grind
theorem add_assoc (a b c : CQ) : (a + b) + c = a + (b + c) := by ext <;> simp <;> grind
theorem zero_add (z : CQ) : 0 + z = z := by ext <;> simp <;> grind
theorem add_zero (z : CQ) : z + 0 = z := by ext <;> simp <;> grind
theorem sub_eq_add_neg (z w : CQ) : z - w = z + (-w) := by ext <;> simp <;> grind
theorem add_neg_cancel (z : CQ) : z + (-z) = 0 := by ext <;> simp <;> grind
theorem mul_comm (z w : CQ) : z * w = w * z := by ext <;> simp <;> grind
theorem mul_assoc (a b c : CQ) : (a * b) * c = a * (b * c) := by ext <;> simp <;> grind
theorem one_mul (z : CQ) : 1 * z = z := by ext <;> simp <;> grind
theorem mul_one (z : CQ) : z * 1 = z := by ext <;> simp <;> grind
theorem zero_mul (z : CQ) : 0 * z = 0 := by ext <;> simp <;> grind
theorem mul_zero (z : CQ) : z * 0 = 0 := by ext <;> simp <;> grind
theorem left_distrib (a b c : CQ) : a * (b + c) = a * b + a * c := by ext <;> simp <;> grind
theorem right_distrib (a b c : CQ) : (a + b) * c = a * c + b * c := by ext <;> simp <;> grind

theorem conj_zero : conj 0 = 0 := by ext <;> simp
theorem conj_one : conj 1 = 1 := by ext <;> simp
theorem conj_ofRat (r : Rat) : conj (ofRat r) = ofRat r := by ext <;> simp
theorem conj_conj (z : CQ) : conj (conj z) = z := by ext <;> simp <;> grind
theorem conj_add (z w : CQ) : conj (z + w) = conj z + conj w := by ext <;> simp <;> grind
theorem conj_sub (z w : CQ) : conj (z - w) = conj z - conj w := by ext <;> simp <;> grind
theorem conj_neg (z : CQ) : conj (-z) = -conj z := by ext <;> simp <;> grind
theorem conj_mul (z w : CQ) : conj (z * w) = conj z * conj w := by ext <;> simp <;> grind
theorem ofRat_mul (r : Rat) (z : CQ) : ofRat r * z = smulR r z := by ext <;> simp <;> grind
theorem ofRat_add (r s : Rat) : ofRat (r + s) = ofRat r + ofRat s := by ext <;> simp <;> grind
theorem ofRat_mul_ofRat (r s : Rat) : ofRat (r * s) = ofRat r * ofRat s := by ext <;> simp <;> grind

theorem conj_mul_self (z : CQ) : conj z * z = ofRat (normSq z) := by
  ext <;> simp [normSq] <;> grind

theorem normSq_nonneg (z : CQ) : 0 ≤ normSq z := by
  unfold normSq
  have h1 := rat_sq_nonneg z.re
  have h2 := rat_sq_nonneg z.im
  grind

theorem normSq_eq_zero_iff (z : CQ) : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have hre : z.re = 0 := by
      by_cases hne : z.re = 0
      · exact hne
      · have hp := rat_sq_pos_of_ne_zero hne
        have hi := rat_sq_nonneg z.im
        grind
    have him : z.im = 0 := by
      by_cases hne : z.im = 0
      · exact hne
      · have hp := rat_sq_pos_of_ne_zero hne
        have hr := rat_sq_nonneg z.re
        grind
    ext <;> simp [hre, him]
  · intro h; subst h; simp [normSq]; grind

theorem normSq_conj (z : CQ) : normSq (conj z) = normSq z := by
  unfold normSq; simp; grind

theorem normSq_mul (z w : CQ) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq; simp; grind

theorem ofRat_inj {r s : Rat} (h : ofRat r = ofRat s) : r = s := by
  have := congrArg CQ.re h
  simpa using this

end CQ

/-! ## Section 3: Finite Sums over `Fin n` -/

def finSum : (n : Nat) → (Fin n → CQ) → CQ
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

def finSumR : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSumR n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → CQ} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumR_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finSumR n f = finSumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumR]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : CQ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, CQ.add_zero]

theorem finSumR_zero (n : Nat) : finSumR n (fun _ => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumR, ih]; grind

theorem finSum_add (n : Nat) (f g : Fin n → CQ) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, CQ.add_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    ext <;> simp <;> grind

theorem finSumR_add (n : Nat) (f g : Fin n → Rat) :
    finSumR n (fun i => f i + g i) = finSumR n f + finSumR n g := by
  induction n with
  | zero => simp only [finSumR]; grind
  | succ n ih =>
    simp only [finSumR]
    rw [ih]; grind

theorem finSum_mul_left (n : Nat) (c : CQ) (f : Fin n → CQ) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum, CQ.mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih, CQ.left_distrib]

theorem finSum_mul_right (n : Nat) (f : Fin n → CQ) (c : CQ) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum, CQ.zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [ih, CQ.right_distrib]

theorem finSumR_mul_left (n : Nat) (c : Rat) (f : Fin n → Rat) :
    finSumR n (fun i => c * f i) = c * finSumR n f := by
  induction n with
  | zero => simp only [finSumR]; grind
  | succ n ih =>
    simp only [finSumR]; rw [ih]; grind

theorem finSum_conj (n : Nat) (f : Fin n → CQ) :
    CQ.conj (finSum n f) = finSum n (fun i => CQ.conj (f i)) := by
  induction n with
  | zero => simp [finSum, CQ.conj_zero]
  | succ n ih =>
    simp only [finSum, CQ.conj_add]
    rw [ih]

theorem finSum_ofRat (n : Nat) (f : Fin n → Rat) :
    finSum n (fun i => CQ.ofRat (f i)) = CQ.ofRat (finSumR n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, finSumR, ih, CQ.ofRat_add]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → CQ) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSumR_const (n : Nat) (c : Rat) : finSumR n (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero => simp only [finSumR]; grind
  | succ n ih =>
    simp only [finSumR, ih]
    have h : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    grind

theorem finSumR_nonneg (n : Nat) (f : Fin n → Rat) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSumR n f := by
  induction n with
  | zero => simp only [finSumR]; grind
  | succ n ih =>
    simp only [finSumR]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    grind

theorem finSumR_eq_zero_iff (n : Nat) (f : Fin n → Rat) (hf : ∀ i, 0 ≤ f i) :
    finSumR n f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [finSumR]
    have hsum : 0 ≤ finSumR n (fun i => f i.castSucc) :=
      finSumR_nonneg n _ (fun i => hf i.castSucc)
    have hlast : 0 ≤ f (Fin.last n) := hf (Fin.last n)
    constructor
    · intro h i
      have hs0 : finSumR n (fun j => f j.castSucc) = 0 := by grind
      have hl0 : f (Fin.last n) = 0 := by grind
      have hcast := (ih (fun j => f j.castSucc) (fun j => hf j.castSucc)).mp hs0
      refine Fin.lastCases hl0 hcast i
    · intro h
      have hs0 := (ih (fun j => f j.castSucc) (fun j => hf j.castSucc)).mpr (fun j => h j.castSucc)
      have hl0 := h (Fin.last n)
      grind

private theorem fin_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.castSucc, Fin.last] at hv
  omega

theorem finSum_delta {n : Nat} (k : Fin n) (f : Fin n → CQ) :
    finSum n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ k
    · have h0 : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : CQ))]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := fin_castSucc_ne_last i
          simp [hne]
      rw [h0]
      simp [CQ.zero_add]
    · intro j
      have hne : Fin.last n ≠ j.castSucc := (fin_castSucc_ne_last j).symm
      have hcongr :
          finSum n (fun i : Fin n => if i.castSucc = j.castSucc then f i.castSucc else 0) =
          finSum n (fun i : Fin n => if i = j then f i.castSucc else 0) := by
        apply finSum_congr
        intro i
        have hiff : i.castSucc = j.castSucc ↔ i = j := Fin.castSucc_inj
        by_cases hij : i = j
        · simp [hij]
        · have : i.castSucc ≠ j.castSucc := fun h => hij (hiff.mp h)
          simp [hij, this]
      simp [hne, hcongr, CQ.add_zero]
      exact ih j (fun i => f i.castSucc)

theorem finSumR_delta {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    finSumR n (fun i => if i = k then f i else 0) = f k := by
  have hc := finSum_delta k (fun i => CQ.ofRat (f i))
  have h1 : finSum n (fun i => if i = k then CQ.ofRat (f i) else 0) =
            CQ.ofRat (finSumR n (fun i => if i = k then f i else 0)) := by
    rw [← finSum_ofRat]
    apply finSum_congr
    intro i
    split <;> rfl
  rw [h1] at hc
  exact CQ.ofRat_inj hc

/-! ## Section 4: Abstract Hermitian PSD Forms, Cauchy-Schwarz, Radical = Isotropic Cone,
    Symmetric-Shift Null-Space Invariance, and Certified Direct GNS Quotient -/

/-- A complex rational vector space structure over `CQ = Q[i]`. -/
structure CQSpace (V : Type u) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : CQ → V → V
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_zero : ∀ c, smul c zero = zero
  zero_smul : ∀ x, smul 0 x = zero
  one_smul : ∀ x, smul 1 x = x
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (c * d) x = smul c (smul d x)

/-- A Hermitian positive-semidefinite sesquilinear form (antilinear in the 1st slot,
    linear in the 2nd slot, matching the Osterwalder-Seiler / mathematical physics convention). -/
structure HermitianPSD {V : Type u} (S : CQSpace V) where
  pair : V → V → CQ
  conj_symm : ∀ x y, pair x y = CQ.conj (pair y x)
  add_right : ∀ x y z, pair x (S.add y z) = pair x y + pair x z
  smul_right : ∀ x c y, pair x (S.smul c y) = c * pair x y
  self_im_zero : ∀ x, (pair x x).im = 0
  self_nonneg : ∀ x, 0 ≤ (pair x x).re

namespace HermitianPSD

variable {V : Type u} {S : CQSpace V} (F : HermitianPSD S)

theorem add_left (x y z : V) : F.pair (S.add x y) z = F.pair x z + F.pair y z := by
  rw [F.conj_symm (S.add x y) z, F.add_right, CQ.conj_add,
      ← F.conj_symm x z, ← F.conj_symm y z]

theorem smul_left (c : CQ) (x y : V) : F.pair (S.smul c x) y = CQ.conj c * F.pair x y := by
  rw [F.conj_symm (S.smul c x) y, F.smul_right, CQ.conj_mul, ← F.conj_symm x y]

theorem zero_right (x : V) : F.pair x S.zero = 0 := by
  have h := F.smul_right x 0 S.zero
  rw [S.zero_smul, CQ.zero_mul] at h
  exact h

theorem zero_left (x : V) : F.pair S.zero x = 0 := by
  rw [F.conj_symm, F.zero_right, CQ.conj_zero]

theorem neg_right (x y : V) : F.pair x (S.neg y) = -F.pair x y := by
  have h : F.pair x y + F.pair x (S.neg y) = 0 := by
    rw [← F.add_right, S.add_neg, F.zero_right]
  ext <;> have hre := congrArg CQ.re h <;> have him := congrArg CQ.im h <;> simp at hre him ⊢ <;> grind

theorem neg_left (x y : V) : F.pair (S.neg x) y = -F.pair x y := by
  rw [F.conj_symm, F.neg_right, CQ.conj_neg, ← F.conj_symm]

theorem expand_self_add (x y : V) (t : CQ) :
    (F.pair (S.add x (S.smul t y)) (S.add x (S.smul t y))).re =
    (F.pair x x).re + 2 * (t * F.pair x y).re + CQ.normSq t * (F.pair y y).re := by
  have h1 : F.pair (S.add x (S.smul t y)) (S.add x (S.smul t y)) =
            F.pair x x + t * F.pair x y + CQ.conj t * F.pair y x +
            CQ.conj t * (t * F.pair y y) := by
    rw [F.add_left, F.add_right, F.add_right, F.smul_left, F.smul_left, F.smul_right, F.smul_right]
    ext <;> simp <;> grind
  have hsym : F.pair y x = CQ.conj (F.pair x y) := F.conj_symm y x
  have him : (F.pair y y).im = 0 := F.self_im_zero y
  rw [h1, hsym]
  simp [CQ.normSq, him]
  grind

/-- **Theorem (Abstract Hermitian Cauchy-Schwarz over Q[i]).**
    For any Hermitian PSD form `F` and any `x y : V`,
    `normSq (F.pair x y) ≤ (F.pair x x).re * (F.pair y y).re`. -/
theorem hermitian_cauchy_schwarz (x y : V) :
    CQ.normSq (F.pair x y) ≤ (F.pair x x).re * (F.pair y y).re := by
  have hy := F.self_nonneg y
  have hx := F.self_nonneg x
  by_cases hy0 : (F.pair y y).re = 0
  · have hxy0 : CQ.normSq (F.pair x y) = 0 := by
      by_cases h0 : CQ.normSq (F.pair x y) = 0
      · exact h0
      · have hnn := CQ.normSq_nonneg (F.pair x y)
        let k : Rat := ((F.pair x x).re + 1) / (2 * CQ.normSq (F.pair x y))
        let t : CQ := CQ.smulR (-k) (CQ.conj (F.pair x y))
        have hge := F.self_nonneg (S.add x (S.smul t y))
        rw [F.expand_self_add x y t, hy0] at hge
        have hre : (t * F.pair x y).re = -k * CQ.normSq (F.pair x y) := by
          simp [t, CQ.normSq]; grind
        rw [hre] at hge
        have hcalc : 2 * (-k * CQ.normSq (F.pair x y)) = -((F.pair x x).re + 1) := by
          dsimp [k]; grind
        grind
    rw [hxy0, hy0]; grind
  · let r : Rat := -(1 / (F.pair y y).re)
    let t : CQ := CQ.smulR r (CQ.conj (F.pair x y))
    have hge := F.self_nonneg (S.add x (S.smul t y))
    rw [F.expand_self_add x y t] at hge
    have hre1 : (t * F.pair x y).re = r * CQ.normSq (F.pair x y) := by
      simp [t, CQ.normSq]; grind
    have hnt : CQ.normSq t = r * r * CQ.normSq (F.pair x y) := by
      simp [t, CQ.normSq]; grind
    rw [hre1, hnt] at hge
    have hmul : 0 ≤ (F.pair y y).re *
        ((F.pair x x).re + 2 * (r * CQ.normSq (F.pair x y)) +
         r * r * CQ.normSq (F.pair x y) * (F.pair y y).re) :=
      Rat.mul_nonneg (by grind) hge
    have hsimp : (F.pair y y).re *
        ((F.pair x x).re + 2 * (r * CQ.normSq (F.pair x y)) +
         r * r * CQ.normSq (F.pair x y) * (F.pair y y).re) =
        (F.pair x x).re * (F.pair y y).re - CQ.normSq (F.pair x y) := by
      dsimp [r]; grind
    grind

/-- The isotropic cone `{x | ⟨x, x⟩ = 0}`. -/
def IsIsotropic (x : V) : Prop := F.pair x x = 0

/-- The sesquilinear radical `{x | ∀ y, ⟨x, y⟩ = 0}`. -/
def InRadical (x : V) : Prop := ∀ y, F.pair x y = 0

/-- **Theorem (Radical-Isotropic Cone Equivalence).**
    For any Hermitian PSD form, `⟨x, x⟩ = 0 ↔ ∀ y, ⟨x, y⟩ = 0`. -/
theorem isotropic_iff_radical (x : V) : F.IsIsotropic x ↔ F.InRadical x := by
  constructor
  · intro hx y
    have hcs := F.hermitian_cauchy_schwarz x y
    have hxre : (F.pair x x).re = 0 := by rw [hx]; rfl
    rw [hxre] at hcs
    have hnn := CQ.normSq_nonneg (F.pair x y)
    have h0 : CQ.normSq (F.pair x y) = 0 := by grind
    exact (CQ.normSq_eq_zero_iff _).mp h0
  · intro hrad
    exact hrad x

theorem radical_zero : F.InRadical S.zero := fun y => F.zero_left y

theorem radical_add {x y : V} (hx : F.InRadical x) (hy : F.InRadical y) :
    F.InRadical (S.add x y) := by
  intro z
  rw [F.add_left, hx z, hy z, CQ.add_zero]

theorem radical_neg {x : V} (hx : F.InRadical x) : F.InRadical (S.neg x) := by
  intro z
  rw [F.neg_left, hx z]
  ext <;> simp

theorem radical_smul (c : CQ) {x : V} (hx : F.InRadical x) : F.InRadical (S.smul c x) := by
  intro z
  rw [F.smul_left, hx z, CQ.mul_zero]

/-- **Theorem (Abstract OS Semigroup Null-Space Invariance via Cauchy-Schwarz).**
    If `τ : V → V` is symmetric with respect to a Hermitian PSD form `F`
    (`⟨τ x, y⟩ = ⟨x, τ y⟩`), then `τ` preserves the null space `InRadical`. -/
theorem symm_op_preserves_radical (τ : V → V)
    (hsymm : ∀ x y, F.pair (τ x) y = F.pair x (τ y))
    {x : V} (hx : F.InRadical x) : F.InRadical (τ x) := by
  rw [← F.isotropic_iff_radical]
  unfold IsIsotropic
  rw [hsymm x (τ x), hx (τ (τ x))]

/-! ### Direct GNS Quotient Type with Certified Positive-Definite Hermitian Inner Product -/

/-- The GNS equivalence relation `x ~ y ↔ x - y ∈ Radical`. -/
def gnsRel (x y : V) : Prop := F.InRadical (S.add x (S.neg y))

/-- The GNS quotient type `V / Radical`, constructed directly as a Lean `Quot`. -/
def GNSQuot : Type u := Quot F.gnsRel

def gnsMk (x : V) : F.GNSQuot := Quot.mk F.gnsRel x
def gnsZero : F.GNSQuot := F.gnsMk S.zero

theorem gnsRel_refl (x : V) : F.gnsRel x x := by
  unfold gnsRel
  rw [S.add_neg]
  exact F.radical_zero

theorem pair_eq_of_gnsRel_left {x₁ x₂ : V} (hx : F.gnsRel x₁ x₂) (y : V) :
    F.pair x₁ y = F.pair x₂ y := by
  have h0 : F.pair (S.add x₁ (S.neg x₂)) y = 0 := hx y
  rw [F.add_left, F.neg_left] at h0
  ext <;> have hre := congrArg CQ.re h0 <;> have him := congrArg CQ.im h0 <;> simp at hre him ⊢ <;> grind

theorem pair_eq_of_gnsRel_right (x : V) {y₁ y₂ : V} (hy : F.gnsRel y₁ y₂) :
    F.pair x y₁ = F.pair x y₂ := by
  rw [F.conj_symm x y₁, F.conj_symm x y₂, F.pair_eq_of_gnsRel_left hy x]

/-- The GNS Hermitian inner product lifted directly onto the quotient type `GNSQuot`. -/
def gnsInner (u v : F.GNSQuot) : CQ :=
  Quot.lift
    (fun x => Quot.lift (fun y => F.pair x y) (fun _ _ hy => F.pair_eq_of_gnsRel_right x hy) v)
    (fun x₁ x₂ hx => by
      refine Quot.ind (β := fun w =>
        Quot.lift (fun y => F.pair x₁ y) (fun _ _ hy => F.pair_eq_of_gnsRel_right x₁ hy) w =
        Quot.lift (fun y => F.pair x₂ y) (fun _ _ hy => F.pair_eq_of_gnsRel_right x₂ hy) w)
        (fun y => F.pair_eq_of_gnsRel_left hx y) v)
    u

theorem gnsInner_mk (x y : V) : F.gnsInner (F.gnsMk x) (F.gnsMk y) = F.pair x y := rfl

theorem gnsInner_conj_symm (u v : F.GNSQuot) :
    F.gnsInner u v = CQ.conj (F.gnsInner v u) := by
  refine Quot.ind (β := fun u => F.gnsInner u v = CQ.conj (F.gnsInner v u)) (fun x => ?_) u
  refine Quot.ind (β := fun v => F.gnsInner (F.gnsMk x) v = CQ.conj (F.gnsInner v (F.gnsMk x))) (fun y => ?_) v
  exact F.conj_symm x y

theorem gnsInner_nonneg (u : F.GNSQuot) : 0 ≤ (F.gnsInner u u).re := by
  refine Quot.ind (β := fun u => 0 ≤ (F.gnsInner u u).re) (fun x => F.self_nonneg x) u

/-- **Theorem (Certified Strict Positive-Definiteness on the GNS Quotient Type).**
    `⟨u, u⟩_GNS = 0 ↔ u = 0` directly on `GNSQuot`. -/
theorem gnsInner_definite (u : F.GNSQuot) :
    F.gnsInner u u = 0 ↔ u = F.gnsZero := by
  refine Quot.ind (β := fun u => F.gnsInner u u = 0 ↔ u = F.gnsZero) (fun x => ?_) u
  constructor
  · intro h
    have hrad : F.InRadical x := (F.isotropic_iff_radical x).mp h
    have hrel : F.gnsRel x S.zero := by
      unfold gnsRel
      have h0 : S.neg S.zero = S.zero := by
        have h1 := S.add_neg S.zero
        rw [S.zero_add] at h1
        exact h1
      rw [h0, S.add_comm, S.zero_add]
      exact hrad
    exact Quot.sound hrel
  · intro h
    rw [h]
    exact F.zero_left S.zero

/-- Induced quotient operator `T̂([x]) = [τ x]` for any linear symmetric operator `τ`. -/
def gnsLiftOp (τ : V → V)
    (hadd : ∀ x y, τ (S.add x y) = S.add (τ x) (τ y))
    (hneg : ∀ x, τ (S.neg x) = S.neg (τ x))
    (hsymm : ∀ x y, F.pair (τ x) y = F.pair x (τ y)) :
    F.GNSQuot → F.GNSQuot :=
  Quot.lift (fun x => F.gnsMk (τ x)) fun x y hxy => by
    apply Quot.sound
    unfold gnsRel at *
    have hlin : S.add (τ x) (S.neg (τ y)) = τ (S.add x (S.neg y)) := by
      rw [hadd, hneg]
    rw [hlin]
    exact F.symm_op_preserves_radical τ hsymm hxy

/-- **Theorem (Induced Quotient Transfer Operator Self-Adjointness).** -/
theorem gnsLiftOp_self_adjoint (τ : V → V)
    (hadd : ∀ x y, τ (S.add x y) = S.add (τ x) (τ y))
    (hneg : ∀ x, τ (S.neg x) = S.neg (τ x))
    (hsymm : ∀ x y, F.pair (τ x) y = F.pair x (τ y))
    (u v : F.GNSQuot) :
    F.gnsInner (F.gnsLiftOp τ hadd hneg hsymm u) v =
    F.gnsInner u (F.gnsLiftOp τ hadd hneg hsymm v) := by
  refine Quot.ind (β := fun u =>
    F.gnsInner (F.gnsLiftOp τ hadd hneg hsymm u) v =
    F.gnsInner u (F.gnsLiftOp τ hadd hneg hsymm v)) (fun x => ?_) u
  refine Quot.ind (β := fun v =>
    F.gnsInner (F.gnsLiftOp τ hadd hneg hsymm (F.gnsMk x)) v =
    F.gnsInner (F.gnsMk x) (F.gnsLiftOp τ hadd hneg hsymm v)) (fun y => ?_) v
  exact hsymm x y

end HermitianPSD

end GNSQuotient
