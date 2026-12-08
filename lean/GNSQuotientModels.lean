/-
  GNSQuotientModels.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-2TBRDN2DE598KSXD (v2):
  "The Quotient That Is Not the Identity: Arbitrary-Depth Degenerate Reflection Pairings,
   Transfer-Operator Null-Space Invariance, and Exact Isometric GNS Reconstruction"

  Module 2: Arbitrary-Depth Finite-State Lattice Chains (q >= 2, m = k + 1 >= 1),
  Non-Circular Factorization, Potts Exact Partition Function & Orthogonal Decomposition,
  Sharp 3-Regime Null-Space Classification, Constructive Right Inverse & Conditional-Expectation
  Splitting, Complete Linearly Independent Null Basis, Depth-Inclusion Invariance,
  Temporal-Shift Intertwining & Null-Space Invariance, Direct Quotient Isometric Equivalence,
  Transfer Contraction, Perron-Consistency Dichotomy (h != 0), and 1+1D Axial-Gauge Bijection.

  Author: Lluis Eriksson
  License: MIT
  Axioms: strictly within [propext, Classical.choice, Quot.sound]; 0 sorry, 0 native_decide.
-/
import Init.Grind
import GNSQuotientCore

namespace GNSQuotient

private theorem finSum_const (n : Nat) (z : CQ) :
    finSum n (fun _ => z) = CQ.ofRat (n : Rat) * z := by
  induction n with
  | zero => simp only [finSum]; ext <;> simp <;> grind
  | succ n ih =>
    simp only [finSum, ih]
    have hn : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    ext <;> simp [hn] <;> grind

private theorem rat_potts_iso_cq (a b q s : Rat) (D P : CQ)
    (hq : q ≠ 0) (hs : s ≠ 0) (heq : s = a - b + q * b) :
    CQ.smulR (1 / (q * s)) (CQ.ofRat (a - b) * D + CQ.ofRat b * P) =
    CQ.ofRat (1 / (q * q)) * P + CQ.ofRat ((a - b) / (q * s)) * (D - CQ.ofRat (1 / q) * P) := by
  have hqs : q * s ≠ 0 := by
    intro h
    have : (q * s) * (1 / s) = 0 := by rw [h]; grind
    have : q = 0 := by grind
    exact hq this
  have hqq : q * q ≠ 0 := by
    intro h
    have : (q * q) * (1 / q) = 0 := by rw [h]; grind
    have : q = 0 := by grind
    exact hq this
  ext <;> simp <;> grind

private theorem normSq_zero_eq : CQ.normSq 0 = 0 := by
  unfold CQ.normSq; simp; grind

/-! ## Section 1: Arbitrary-Depth Half-Space Configurations and Sums -/

/-- Future trajectory of `k` time slices beyond the boundary slice `x_0 : Fin q`.
    Thus total half-space depth is `m = k + 1 >= 1`. -/
abbrev Future (q : Nat) : Nat → Type
  | 0 => Unit
  | k + 1 => Fin q × Future q k

instance instDecEqFuture (q : Nat) : (k : Nat) → DecidableEq (Future q k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI := instDecEqFuture q k
    inferInstanceAs (DecidableEq (Fin q × Future q k))

/-- Half-space observables of depth `m = k + 1`: functions `Fin q × Future q k → CQ`. -/
abbrev Obs (q k : Nat) : Type := Fin q × Future q k → CQ

def futureSum (q : Nat) : (k : Nat) → (Future q k → CQ) → CQ
  | 0, f => f ()
  | k + 1, f => finSum q (fun x => futureSum q k (fun y => f (x, y)))

def futureSumR (q : Nat) : (k : Nat) → (Future q k → Rat) → Rat
  | 0, f => f ()
  | k + 1, f => finSumR q (fun x => futureSumR q k (fun y => f (x, y)))

theorem futureSum_congr {q k : Nat} {f g : Future q k → CQ} (h : ∀ y, f y = g y) :
    futureSum q k f = futureSum q k g := by
  induction k with
  | zero => exact h ()
  | succ k ih =>
    simp only [futureSum]
    apply finSum_congr
    intro x
    exact ih (fun y => h (x, y))

theorem futureSumR_congr {q k : Nat} {f g : Future q k → Rat} (h : ∀ y, f y = g y) :
    futureSumR q k f = futureSumR q k g := by
  induction k with
  | zero => exact h ()
  | succ k ih =>
    simp only [futureSumR]
    apply finSumR_congr
    intro x
    exact ih (fun y => h (x, y))

theorem futureSum_zero (q k : Nat) : futureSum q k (fun _ => (0 : CQ)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [futureSum]
    rw [finSum_congr (fun _ => ih)]
    exact finSum_zero q

theorem futureSum_add (q k : Nat) (f g : Future q k → CQ) :
    futureSum q k (fun y => f y + g y) = futureSum q k f + futureSum q k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [futureSum]
    rw [finSum_congr (fun x => ih (fun y => f (x, y)) (fun y => g (x, y)))]
    exact finSum_add q _ _

theorem futureSum_mul_left (q k : Nat) (c : CQ) (f : Future q k → CQ) :
    futureSum q k (fun y => c * f y) = c * futureSum q k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [futureSum]
    rw [finSum_congr (fun x => ih (fun y => f (x, y)))]
    exact finSum_mul_left q c _

theorem futureSum_mul_right (q k : Nat) (f : Future q k → CQ) (c : CQ) :
    futureSum q k (fun y => f y * c) = futureSum q k f * c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [futureSum]
    rw [finSum_congr (fun x => ih (fun y => f (x, y)))]
    exact finSum_mul_right q _ c

theorem futureSum_conj (q k : Nat) (f : Future q k → CQ) :
    CQ.conj (futureSum q k f) = futureSum q k (fun y => CQ.conj (f y)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [futureSum, finSum_conj]
    apply finSum_congr
    intro x
    exact ih (fun y => f (x, y))

theorem futureSum_ofRat (q k : Nat) (f : Future q k → Rat) :
    futureSum q k (fun y => CQ.ofRat (f y)) = CQ.ofRat (futureSumR q k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [futureSum, futureSumR]
    rw [finSum_congr (fun x => ih (fun y => f (x, y))), finSum_ofRat]

theorem futureSum_delta (q : Nat) : (k : Nat) → (y0 : Future q k) → (f : Future q k → CQ) →
    futureSum q k (fun y => if y = y0 then f y else 0) = f y0
  | 0, (), f => by simp [futureSum]
  | k + 1, (x0, y0), f => by
    simp only [futureSum]
    have hcongr : ∀ x : Fin q,
        futureSum q k (fun y => if (x, y) = (x0, y0) then f (x, y) else 0) =
        if x = x0 then futureSum q k (fun y => if y = y0 then f (x0, y) else 0) else 0 := by
      intro x
      by_cases hx : x = x0
      · subst hx
        simp only [ite_true]
        apply futureSum_congr
        intro y
        by_cases hy : y = y0
        · subst hy; simp
        · have hne : (x, y) ≠ (x, y0) := fun h => hy (congrArg Prod.snd h)
          simp [hy, hne]
      · simp only [hx, ite_false]
        rw [futureSum_congr (g := fun _ => (0 : CQ))]
        · exact futureSum_zero q k
        · intro y
          have hne : (x, y) ≠ (x0, y0) := fun h => hx (congrArg Prod.fst h)
          simp [hne]
    rw [finSum_congr hcongr, finSum_delta x0 (fun _ => futureSum q k (fun y => if y = y0 then f (x0, y) else 0))]
    exact futureSum_delta q k y0 (fun y => f (x0, y))

theorem futureSum_swap_fin (q m k : Nat) (f : Future q k → Fin m → CQ) :
    futureSum q k (fun y => finSum m (fun i => f y i)) =
    finSum m (fun i => futureSum q k (fun y => f y i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [futureSum]
    rw [finSum_congr (fun x => ih (fun y i => f (x, y) i))]
    exact finSum_swap q m _

/-- Complex rational vector space structure on `Obs q k`. -/
def obsSpace (q k : Nat) : CQSpace (Obs q k) where
  zero := fun _ => 0
  add := fun A B p => A p + B p
  neg := fun A p => -A p
  smul := fun c A p => c * A p
  add_comm := fun A B => funext (fun p => CQ.add_comm (A p) (B p))
  add_assoc := fun A B C => funext (fun p => CQ.add_assoc (A p) (B p) (C p))
  zero_add := fun A => funext (fun p => CQ.zero_add (A p))
  add_neg := fun A => funext (fun p => CQ.add_neg_cancel (A p))
  smul_zero := fun c => funext (fun _ => CQ.mul_zero c)
  zero_smul := fun A => funext (fun p => CQ.zero_mul (A p))
  one_smul := fun A => funext (fun p => CQ.one_mul (A p))
  smul_add := fun c A B => funext (fun p => CQ.left_distrib c (A p) (B p))
  add_smul := fun c d A => funext (fun p => CQ.right_distrib c d (A p))
  mul_smul := fun c d A => funext (fun p => CQ.mul_assoc c d (A p))

/-! ## Section 2: Non-Circular Boltzmann Weights, Reflected Pairing, and Reconstruction Map `Φ_m` -/

/-- Half-chain open-boundary Boltzmann weight `W_m(x_0, y)` for arbitrary symmetric kernel `K`. -/
def halfWeight {q : Nat} (K : Fin q → Fin q → Rat) : (k : Nat) → Fin q → Future q k → Rat
  | 0, _, () => 1
  | k + 1, c, (x₁, y') => K c x₁ * halfWeight K k x₁ y'

/-- Perron-weighted half-chain Boltzmann weight `W_m^(ψ)(x_0, y)`. -/
def halfWeightPsi {q : Nat} (K : Fin q → Fin q → Rat) (psi : Fin q → Rat) :
    (k : Nat) → Fin q → Future q k → Rat
  | 0, c, () => psi c
  | k + 1, c, (x₁, y') => K c x₁ * halfWeightPsi K psi k x₁ y'

/-- **Non-Circular Reflected Pairing** built directly from the Boltzmann weights `K` and `halfWeight`,
    without referencing `phiMap` or any transfer matrix. -/
def reflPairing {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat) (A B : Obs q k) : CQ :=
  finSum q (fun b =>
    futureSum q k (fun yL =>
      finSum q (fun c =>
        futureSum q k (fun yR =>
          CQ.conj (A (b, yL)) * B (c, yR) *
          CQ.ofRat (halfWeight K k b yL * K b c * halfWeight K k c yR)))))

/-- Perron-weighted reflected pairing (non-circular). -/
def reflPairingPsi {q : Nat} (K : Fin q → Fin q → Rat) (psi : Fin q → Rat)
    (k : Nat) (A B : Obs q k) : CQ :=
  finSum q (fun b =>
    futureSum q k (fun yL =>
      finSum q (fun c =>
        futureSum q k (fun yR =>
          CQ.conj (A (b, yL)) * B (c, yR) *
          CQ.ofRat (halfWeightPsi K psi k b yL * K b c * halfWeightPsi K psi k c yR)))))

/-- **Independently Defined Future-Integration (Boundary-Collapse) Map** `Φ_m : Obs q k → (Fin q → CQ)`. -/
def phiMap {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat) (A : Obs q k) (c : Fin q) : CQ :=
  futureSum q k (fun y => CQ.ofRat (halfWeight K k c y) * A (c, y))

/-- Perron-weighted future-integration map `Φ_m^(ψ)`. -/
def phiMapPsi {q : Nat} (K : Fin q → Fin q → Rat) (psi : Fin q → Rat)
    (k : Nat) (A : Obs q k) (c : Fin q) : CQ :=
  futureSum q k (fun y => CQ.ofRat (halfWeightPsi K psi k c y) * A (c, y))

/-- Boundary kernel sesquilinear form `⟨v, w⟩_K = ∑_{b,c} conj(v_b) K(b,c) w_c`. -/
def kernelForm {q : Nat} (K : Fin q → Fin q → Rat) (v w : Fin q → CQ) : CQ :=
  finSum q (fun b => finSum q (fun c => CQ.conj (v b) * CQ.ofRat (K b c) * w c))

/-- Open-boundary partition function `Z_{2m} = ∑_{b,yL,c,yR} W(b,yL) K(b,c) W(c,yR)`. -/
def partitionZ {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat) : Rat :=
  finSumR q (fun b =>
    futureSumR q k (fun yL =>
      finSumR q (fun c =>
        futureSumR q k (fun yR =>
          halfWeight K k b yL * K b c * halfWeight K k c yR))))

/-- **Theorem 1 (Non-Circular Arbitrary-Depth Factorization).**
    For ANY finite alphabet size `q`, ANY depth `m = k + 1`, ANY real kernel `K`, and ALL `A, B`,
    `reflPairing K k A B = kernelForm K (phiMap K k A) (phiMap K k B)`. -/
theorem reflPairing_eq_kernelForm {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat) (A B : Obs q k) :
    reflPairing K k A B = kernelForm K (phiMap K k A) (phiMap K k B) := by
  unfold reflPairing kernelForm phiMap
  apply finSum_congr
  intro b
  rw [futureSum_swap_fin]
  apply finSum_congr
  intro c
  rw [futureSum_conj, ← futureSum_mul_right, ← futureSum_mul_right]
  apply futureSum_congr
  intro yL
  rw [← futureSum_mul_left]
  apply futureSum_congr
  intro yR
  rw [CQ.conj_mul, CQ.conj_ofRat, CQ.ofRat_mul_ofRat, CQ.ofRat_mul_ofRat]
  ext <;> simp <;> grind

/-- **Theorem 1b (Perron-Weighted Arbitrary-Depth Factorization).** -/
theorem reflPairingPsi_eq_kernelForm {q : Nat} (K : Fin q → Fin q → Rat) (psi : Fin q → Rat)
    (k : Nat) (A B : Obs q k) :
    reflPairingPsi K psi k A B = kernelForm K (phiMapPsi K psi k A) (phiMapPsi K psi k B) := by
  unfold reflPairingPsi kernelForm phiMapPsi
  apply finSum_congr
  intro b
  rw [futureSum_swap_fin]
  apply finSum_congr
  intro c
  rw [futureSum_conj, ← futureSum_mul_right, ← futureSum_mul_right]
  apply futureSum_congr
  intro yL
  rw [← futureSum_mul_left]
  apply futureSum_congr
  intro yR
  rw [CQ.conj_mul, CQ.conj_ofRat, CQ.ofRat_mul_ofRat, CQ.ofRat_mul_ofRat]
  ext <;> simp <;> grind

theorem kernelForm_conj_symm {q : Nat} (K : Fin q → Fin q → Rat)
    (hK : ∀ b c, K b c = K c b) (v w : Fin q → CQ) :
    kernelForm K v w = CQ.conj (kernelForm K w v) := by
  unfold kernelForm
  rw [finSum_conj, finSum_swap]
  apply finSum_congr
  intro b
  rw [finSum_conj]
  apply finSum_congr
  intro c
  rw [hK b c, CQ.conj_mul, CQ.conj_mul, CQ.conj_conj, CQ.conj_ofRat]
  ext <;> simp <;> grind

theorem phiMap_add {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat) (A B : Obs q k) (c : Fin q) :
    phiMap K k (fun p => A p + B p) c = phiMap K k A c + phiMap K k B c := by
  unfold phiMap
  rw [← futureSum_add]
  apply futureSum_congr
  intro y
  exact CQ.left_distrib _ _ _

theorem phiMap_smul {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat) (z : CQ) (A : Obs q k) (c : Fin q) :
    phiMap K k (fun p => z * A p) c = z * phiMap K k A c := by
  unfold phiMap
  rw [← futureSum_mul_left]
  apply futureSum_congr
  intro y
  ext <;> simp <;> grind

theorem kernelForm_add_right {q : Nat} (K : Fin q → Fin q → Rat) (u v w : Fin q → CQ) :
    kernelForm K u (fun c => v c + w c) = kernelForm K u v + kernelForm K u w := by
  unfold kernelForm
  rw [← finSum_add]
  apply finSum_congr
  intro b
  rw [← finSum_add]
  apply finSum_congr
  intro c
  exact CQ.left_distrib _ _ _

theorem kernelForm_smul_right {q : Nat} (K : Fin q → Fin q → Rat) (z : CQ) (u v : Fin q → CQ) :
    kernelForm K u (fun c => z * v c) = z * kernelForm K u v := by
  unfold kernelForm
  rw [← finSum_mul_left]
  apply finSum_congr
  intro b
  rw [← finSum_mul_left]
  apply finSum_congr
  intro c
  ext <;> simp <;> grind

/-! ## Section 3: q-State Potts Kernel, Exact Partition Function, Orthogonal Decomposition,
    and Sharp Three-Regime Null-Space Classification -/

/-- The `q`-state Potts bond kernel `K_{a,b}^{(q)}(i,j) = a` if `i = j` else `b`.
    Specializes to the `Z_2` Ising kernel at `q = 2` with `a = exp(β), b = exp(-β)`. -/
def pottsK (q : Nat) (a b : Rat) (i j : Fin q) : Rat :=
  if i = j then a else b

theorem pottsK_symm (q : Nat) (a b : Rat) (i j : Fin q) : pottsK q a b i j = pottsK q a b j i := by
  unfold pottsK
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h, h']

/-- Constant row sum `S_q(a, b) = a + (q - 1) b` of `K_{a,b}^{(q)}` for `q >= 1`. -/
def pottsRowSum (q : Nat) (a b : Rat) : Rat := a + ((q - 1 : Nat) : Rat) * b

theorem pottsK_row_sum {q : Nat} (hq : 1 ≤ q) (a b : Rat) (i : Fin q) :
    finSumR q (fun j => pottsK q a b i j) = pottsRowSum q a b := by
  have hsplit : ∀ j : Fin q, pottsK q a b i j = b + (if j = i then a - b else 0) := by
    intro j
    unfold pottsK
    by_cases h : i = j
    · subst h; simp; grind
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [h, h']; grind
  rw [finSumR_congr hsplit, finSumR_add, finSumR_const, finSumR_delta i (fun _ => a - b)]
  unfold pottsRowSum
  have hq' : (q : Rat) = ((q - 1 : Nat) : Rat) + 1 := by
    have : q = (q - 1) + 1 := by omega
    have hcast : (q : Rat) = (((q - 1) + 1 : Nat) : Rat) := by rw [← this]
    grind
  grind

/-- Exact sum of open-boundary half-chain weights: `∑_y W_m(c, y) = S_q(a, b)^k`. -/
theorem potts_halfWeight_sum {q : Nat} (hq : 1 ≤ q) (a b : Rat) (k : Nat) (c : Fin q) :
    futureSumR q k (fun y => halfWeight (pottsK q a b) k c y) = (pottsRowSum q a b) ^ k := by
  induction k generalizing c with
  | zero =>
    simp only [futureSumR, halfWeight]
    grind
  | succ k ih =>
    simp only [futureSumR, halfWeight]
    have hstep : ∀ x₁ : Fin q,
        futureSumR q k (fun y' => pottsK q a b c x₁ * halfWeight (pottsK q a b) k x₁ y') =
        pottsK q a b c x₁ * (pottsRowSum q a b) ^ k := by
      intro x₁
      have hpull : ∀ (m : Nat) (r : Rat) (g : Future q m → Rat),
          futureSumR q m (fun z => r * g z) = r * futureSumR q m g := by
        intro m r g
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [futureSumR]
          rw [finSumR_congr (fun x => ihm (fun y => g (x, y))), finSumR_mul_left]
      rw [hpull k (pottsK q a b c x₁) (fun y' => halfWeight (pottsK q a b) k x₁ y'), ih x₁]
    rw [finSumR_congr hstep]
    have hmulR : ∀ (n : Nat) (f : Fin n → Rat) (r : Rat),
        finSumR n (fun i => f i * r) = finSumR n f * r := by
      intro n f r
      induction n with
      | zero => simp only [finSumR]; grind
      | succ n ihn => simp only [finSumR, ihn]; grind
    rw [hmulR q (fun x₁ => pottsK q a b c x₁) ((pottsRowSum q a b) ^ k), pottsK_row_sum hq a b c]
    grind

/-- **Theorem 2 (Exact Open-Boundary Potts Partition Function).**
    `Z_{2(k+1)} = q * (a + (q - 1)b)^(2k + 1)`. -/
theorem potts_partition_exact {q : Nat} (hq : 1 ≤ q) (a b : Rat) (k : Nat) :
    partitionZ (pottsK q a b) k = (q : Rat) * (pottsRowSum q a b) ^ (2 * k + 1) := by
  have h1 : CQ.ofRat (partitionZ (pottsK q a b) k) =
            reflPairing (pottsK q a b) k (fun _ => 1) (fun _ => 1) := by
    unfold partitionZ reflPairing
    rw [← finSum_ofRat]
    apply finSum_congr; intro b'
    rw [← futureSum_ofRat]
    apply futureSum_congr; intro yL
    rw [← finSum_ofRat]
    apply finSum_congr; intro c'
    rw [← futureSum_ofRat]
    apply futureSum_congr; intro yR
    simp [CQ.conj_one, CQ.one_mul]
  rw [reflPairing_eq_kernelForm] at h1
  have hphi : ∀ c : Fin q, phiMap (pottsK q a b) k (fun _ => 1) c =
              CQ.ofRat ((pottsRowSum q a b) ^ k) := by
    intro c
    unfold phiMap
    rw [futureSum_congr (fun y => CQ.mul_one _), futureSum_ofRat, potts_halfWeight_sum hq a b k c]
  have hkform : kernelForm (pottsK q a b) (phiMap (pottsK q a b) k (fun _ => 1))
                (phiMap (pottsK q a b) k (fun _ => 1)) =
                CQ.ofRat ((q : Rat) * (pottsRowSum q a b) ^ (2 * k + 1)) := by
    unfold kernelForm
    have hinner : ∀ b' : Fin q,
        finSum q (fun c' => CQ.conj (phiMap (pottsK q a b) k (fun _ => 1) b') *
          CQ.ofRat (pottsK q a b b' c') * phiMap (pottsK q a b) k (fun _ => 1) c') =
        CQ.ofRat ((pottsRowSum q a b) ^ (2 * k + 1)) := by
      intro b'
      have hterm : ∀ c' : Fin q,
          CQ.conj (phiMap (pottsK q a b) k (fun _ => 1) b') *
          CQ.ofRat (pottsK q a b b' c') * phiMap (pottsK q a b) k (fun _ => 1) c' =
          CQ.ofRat ((pottsRowSum q a b) ^ k * (pottsRowSum q a b) ^ k * pottsK q a b b' c') := by
        intro c'
        rw [hphi b', hphi c', CQ.conj_ofRat]
        ext <;> simp <;> grind
      rw [finSum_congr hterm, finSum_ofRat, finSumR_mul_left, pottsK_row_sum hq a b b']
      congr 1
      have h1' : 2 * k + 1 = k + k + 1 := by omega
      rw [h1']
      have hadd : ∀ m n : Nat, (pottsRowSum q a b) ^ (m + n) =
          (pottsRowSum q a b) ^ m * (pottsRowSum q a b) ^ n := by
        intro m n
        induction n with
        | zero => simp
        | succ n ihn =>
          have : m + (n + 1) = (m + n) + 1 := by omega
          rw [this]
          have hstep1 : (pottsRowSum q a b) ^ ((m + n) + 1) =
              (pottsRowSum q a b) ^ (m + n) * pottsRowSum q a b := by grind
          have hstep2 : (pottsRowSum q a b) ^ (n + 1) =
              (pottsRowSum q a b) ^ n * pottsRowSum q a b := by grind
          rw [hstep1, ihn, hstep2]; grind
      rw [hadd (k + k) 1, hadd k k]
      have hp1 : (pottsRowSum q a b) ^ 1 = pottsRowSum q a b := by grind
      rw [hp1]
    rw [finSum_congr hinner, finSum_ofRat, finSumR_const]
  rw [hkform] at h1
  exact CQ.ofRat_inj h1

theorem potts_partition_pos {q : Nat} (hq : 1 ≤ q) {a b : Rat} (hS : 0 < pottsRowSum q a b) (k : Nat) :
    0 < partitionZ (pottsK q a b) k := by
  rw [potts_partition_exact hq a b k]
  exact Rat.mul_pos (rat_nat_pos (by omega)) (rat_pow_pos hS (2 * k + 1))

/-- **Theorem 3a (Potts Sum-of-Squares Decomposition for all `q >= 1`).**
    `⟨v, v⟩_{K_{a,b}} = (a - b) ∑_c |v_c|² + b |∑_c v_c|²`. -/
theorem potts_kernelForm_self {q : Nat} (a b : Rat) (v : Fin q → CQ) :
    kernelForm (pottsK q a b) v v =
    CQ.ofRat ((a - b) * finSumR q (fun c => CQ.normSq (v c)) + b * CQ.normSq (finSum q v)) := by
  unfold kernelForm
  have hsplit : ∀ b' : Fin q,
      finSum q (fun c' => CQ.conj (v b') * CQ.ofRat (pottsK q a b b' c') * v c') =
      CQ.ofRat (a - b) * CQ.ofRat (CQ.normSq (v b')) +
      CQ.ofRat b * (CQ.conj (v b') * finSum q v) := by
    intro b'
    have hterm : ∀ c' : Fin q,
        CQ.conj (v b') * CQ.ofRat (pottsK q a b b' c') * v c' =
        (if c' = b' then CQ.ofRat (a - b) * (CQ.conj (v b') * v b') else 0) +
        CQ.ofRat b * (CQ.conj (v b') * v c') := by
      intro c'
      unfold pottsK
      by_cases h : b' = c'
      · subst h
        simp only [ite_true]
        ext <;> simp <;> grind
      · have h' : c' ≠ b' := fun hcb => h hcb.symm
        simp only [h, h', ite_false]
        ext <;> simp <;> grind
    rw [finSum_congr hterm, finSum_add, finSum_delta b' (fun _ => CQ.ofRat (a - b) * (CQ.conj (v b') * v b'))]
    rw [CQ.conj_mul_self, finSum_mul_left, finSum_mul_left]
  rw [finSum_congr hsplit, finSum_add, finSum_mul_left, finSum_mul_left,
      finSum_mul_right, ← finSum_conj, CQ.conj_mul_self, finSum_ofRat]
  ext <;> simp <;> grind

/-- **Theorem 3b (Sharp Orthogonal Mean/Fluctuation Decomposition for all `q >= 1`).**
    `q * ⟨v, v⟩_{K_{a,b}} = (a + (q-1)b) |∑_c v_c|² + ((a - b) / 2) ∑_{c,d} |v_c - v_d|²`. -/
theorem potts_orthogonal_decomp {q : Nat} (hq : 1 ≤ q) (a b : Rat) (v : Fin q → CQ) :
    (q : Rat) * (kernelForm (pottsK q a b) v v).re =
    pottsRowSum q a b * CQ.normSq (finSum q v) +
    ((a - b) / 2) * finSumR q (fun c => finSumR q (fun d => CQ.normSq (v c - v d))) := by
  have hdiff : CQ.ofRat (finSumR q (fun c => finSumR q (fun d => CQ.normSq (v c - v d)))) =
      CQ.ofRat (2 * (q : Rat) * finSumR q (fun c => CQ.normSq (v c)) - 2 * CQ.normSq (finSum q v)) := by
    have hexp : ∀ c d : Fin q,
        CQ.ofRat (CQ.normSq (v c - v d)) =
        CQ.ofRat (CQ.normSq (v c)) + CQ.ofRat (CQ.normSq (v d)) -
        CQ.conj (v c) * v d - CQ.conj (v d) * v c := by
      intro c d
      ext <;> simp [CQ.normSq] <;> grind
    rw [← finSum_ofRat]
    have h1 : finSum q (fun c => CQ.ofRat (finSumR q (fun d => CQ.normSq (v c - v d)))) =
              finSum q (fun c => finSum q (fun d => CQ.ofRat (CQ.normSq (v c - v d)))) := by
      apply finSum_congr; intro c; rw [← finSum_ofRat]
    rw [h1]
    have h2 : ∀ c : Fin q,
        finSum q (fun d => CQ.ofRat (CQ.normSq (v c - v d))) =
        CQ.ofRat ((q : Rat) * CQ.normSq (v c)) + CQ.ofRat (finSumR q (fun d => CQ.normSq (v d))) -
        CQ.conj (v c) * finSum q v - CQ.conj (finSum q v) * v c := by
      intro c
      have hrow : ∀ d : Fin q,
          CQ.ofRat (CQ.normSq (v c - v d)) =
          (CQ.ofRat (CQ.normSq (v c)) + CQ.ofRat (CQ.normSq (v d))) +
          (-(CQ.conj (v c) * v d) + -(CQ.conj (v d) * v c)) := by
        intro d
        rw [hexp c d]
        ext <;> simp <;> grind
      rw [finSum_congr hrow, finSum_add, finSum_add, finSum_add]
      have hc1 : finSum q (fun _ => CQ.ofRat (CQ.normSq (v c))) = CQ.ofRat ((q : Rat) * CQ.normSq (v c)) := by
        rw [finSum_ofRat, finSumR_const]
      have hc2 : finSum q (fun d => CQ.ofRat (CQ.normSq (v d))) = CQ.ofRat (finSumR q (fun d => CQ.normSq (v d))) :=
        finSum_ofRat q _
      have hc3 : finSum q (fun d => -(CQ.conj (v c) * v d)) = -(CQ.conj (v c) * finSum q v) := by
        have hneg : ∀ d, -(CQ.conj (v c) * v d) = (-(CQ.conj (v c))) * v d := by
          intro d; ext <;> simp <;> grind
        rw [finSum_congr hneg, finSum_mul_left]
        ext <;> simp <;> grind
      have hc4 : finSum q (fun d => -(CQ.conj (v d) * v c)) = -(CQ.conj (finSum q v) * v c) := by
        have hneg : ∀ d, -(CQ.conj (v d) * v c) = CQ.conj (v d) * (-(v c)) := by
          intro d; ext <;> simp <;> grind
        rw [finSum_congr hneg, finSum_mul_right, ← finSum_conj]
        ext <;> simp <;> grind
      rw [hc1, hc2, hc3, hc4]
      ext <;> simp <;> grind
    rw [finSum_congr h2]
    have hsplit2 : ∀ c : Fin q,
        CQ.ofRat ((q : Rat) * CQ.normSq (v c)) + CQ.ofRat (finSumR q (fun d => CQ.normSq (v d))) -
        CQ.conj (v c) * finSum q v - CQ.conj (finSum q v) * v c =
        (CQ.ofRat ((q : Rat) * CQ.normSq (v c)) + CQ.ofRat (finSumR q (fun d => CQ.normSq (v d)))) +
        (-(CQ.conj (v c) * finSum q v) + -(CQ.conj (finSum q v) * v c)) := by
      intro c; ext <;> simp <;> grind
    rw [finSum_congr hsplit2, finSum_add, finSum_add, finSum_add]
    have ha1 : finSum q (fun c => CQ.ofRat ((q : Rat) * CQ.normSq (v c))) =
               CQ.ofRat ((q : Rat) * finSumR q (fun c => CQ.normSq (v c))) := by
      rw [finSum_ofRat, finSumR_mul_left]
    have ha2 : finSum q (fun _ => CQ.ofRat (finSumR q (fun d => CQ.normSq (v d)))) =
               CQ.ofRat ((q : Rat) * finSumR q (fun d => CQ.normSq (v d))) := by
      rw [finSum_ofRat, finSumR_const]
    have ha3 : finSum q (fun c => -(CQ.conj (v c) * finSum q v)) = -CQ.ofRat (CQ.normSq (finSum q v)) := by
      have hneg : ∀ c, -(CQ.conj (v c) * finSum q v) = CQ.conj (v c) * (-(finSum q v)) := by
        intro c; ext <;> simp <;> grind
      rw [finSum_congr hneg, finSum_mul_right, ← finSum_conj]
      have hm : CQ.conj (finSum q v) * -(finSum q v) = -(CQ.conj (finSum q v) * finSum q v) := by
        ext <;> simp <;> grind
      rw [hm, CQ.conj_mul_self]
    have ha4 : finSum q (fun c => -(CQ.conj (finSum q v) * v c)) = -CQ.ofRat (CQ.normSq (finSum q v)) := by
      have hneg : ∀ c, -(CQ.conj (finSum q v) * v c) = (-(CQ.conj (finSum q v))) * v c := by
        intro c; ext <;> simp <;> grind
      rw [finSum_congr hneg, finSum_mul_left]
      have hm : -(CQ.conj (finSum q v)) * finSum q v = -(CQ.conj (finSum q v) * finSum q v) := by
        ext <;> simp <;> grind
      rw [hm, CQ.conj_mul_self]
    rw [ha1, ha2, ha3, ha4]
    ext <;> simp <;> grind
  have hdiffR := CQ.ofRat_inj hdiff
  rw [potts_kernelForm_self, hdiffR]
  simp only [CQ.ofRat_re]
  unfold pottsRowSum
  have hq' : (q : Rat) = ((q - 1 : Nat) : Rat) + 1 := by
    have : q = (q - 1) + 1 := by omega
    have hcast : (q : Rat) = (((q - 1) + 1 : Nat) : Rat) := by rw [← this]
    grind
  grind

/-- **Theorem 4 (Sharp Arbitrary-Depth Reflection Positivity for q-State Potts).**
    Holds for EVERY `q >= 1`, EVERY depth `m = k + 1`, whenever `a >= b` and `a + (q - 1)b >= 0`. -/
theorem potts_reflection_positivity {q : Nat} (hq : 1 ≤ q) {a b : Rat}
    (hab : b ≤ a) (hS : 0 ≤ pottsRowSum q a b) (k : Nat) (A : Obs q k) :
    0 ≤ (reflPairing (pottsK q a b) k A A).re := by
  rw [reflPairing_eq_kernelForm]
  have hdecomp := potts_orthogonal_decomp hq a b (phiMap (pottsK q a b) k A)
  have h1 : 0 ≤ pottsRowSum q a b * CQ.normSq (finSum q (phiMap (pottsK q a b) k A)) :=
    Rat.mul_nonneg hS (CQ.normSq_nonneg _)
  have h2 : 0 ≤ ((a - b) / 2) *
      finSumR q (fun c => finSumR q (fun d => CQ.normSq (phiMap (pottsK q a b) k A c - phiMap (pottsK q a b) k A d))) := by
    apply Rat.mul_nonneg
    · exact rat_div_nonneg (by grind) (by decide)
    · exact finSumR_nonneg q _ (fun c => finSumR_nonneg q _ (fun d => CQ.normSq_nonneg _))
  have hqpos : (0 : Rat) < (q : Rat) := rat_nat_pos (by omega)
  have hprod : 0 ≤ (q : Rat) * (kernelForm (pottsK q a b) (phiMap (pottsK q a b) k A) (phiMap (pottsK q a b) k A)).re := by
    grind
  have hdiv := rat_div_nonneg hprod hqpos
  have hcancel : ((q : Rat) * (kernelForm (pottsK q a b) (phiMap (pottsK q a b) k A) (phiMap (pottsK q a b) k A)).re) / (q : Rat) =
                 (kernelForm (pottsK q a b) (phiMap (pottsK q a b) k A) (phiMap (pottsK q a b) k A)).re := by
    grind
  grind

/-- **Theorem 5 (Exact Null-Space Characterization in the Ferromagnetic Regime).**
    For `a > b` and `a + (q - 1)b > 0`, `⟨A, A⟩_m = 0 ↔ Φ_m A = 0`. -/
theorem potts_null_iff_ker_phi {q : Nat} (hq : 1 ≤ q) {a b : Rat}
    (hab : b < a) (hS : 0 < pottsRowSum q a b) (k : Nat) (A : Obs q k) :
    reflPairing (pottsK q a b) k A A = 0 ↔ ∀ c, phiMap (pottsK q a b) k A c = 0 := by
  constructor
  · intro h0 c
    rw [reflPairing_eq_kernelForm] at h0
    have hre : (kernelForm (pottsK q a b) (phiMap (pottsK q a b) k A) (phiMap (pottsK q a b) k A)).re = 0 := by
      rw [h0]; rfl
    have hdecomp := potts_orthogonal_decomp hq a b (phiMap (pottsK q a b) k A)
    rw [hre] at hdecomp
    have h1 : 0 ≤ pottsRowSum q a b * CQ.normSq (finSum q (phiMap (pottsK q a b) k A)) :=
      Rat.mul_nonneg (by grind) (CQ.normSq_nonneg _)
    have hsum_nn : 0 ≤ finSumR q (fun c' => finSumR q (fun d' =>
        CQ.normSq (phiMap (pottsK q a b) k A c' - phiMap (pottsK q a b) k A d'))) :=
      finSumR_nonneg q _ (fun c' => finSumR_nonneg q _ (fun d' => CQ.normSq_nonneg _))
    have h2 : 0 ≤ ((a - b) / 2) * finSumR q (fun c' => finSumR q (fun d' =>
        CQ.normSq (phiMap (pottsK q a b) k A c' - phiMap (pottsK q a b) k A d'))) :=
      Rat.mul_nonneg (rat_div_nonneg (by grind) (by decide)) hsum_nn
    have hmean0 : pottsRowSum q a b * CQ.normSq (finSum q (phiMap (pottsK q a b) k A)) = 0 := by grind
    have hfluct0 : ((a - b) / 2) * finSumR q (fun c' => finSumR q (fun d' =>
        CQ.normSq (phiMap (pottsK q a b) k A c' - phiMap (pottsK q a b) k A d'))) = 0 := by grind
    have hsumv0 : finSum q (phiMap (pottsK q a b) k A) = 0 := by
      have hns : CQ.normSq (finSum q (phiMap (pottsK q a b) k A)) = 0 := by grind
      exact (CQ.normSq_eq_zero_iff _).mp hns
    have hdiff0 : finSumR q (fun c' => finSumR q (fun d' =>
        CQ.normSq (phiMap (pottsK q a b) k A c' - phiMap (pottsK q a b) k A d'))) = 0 := by
      have hpos : (a - b) / 2 ≠ 0 := by grind
      grind
    have hall := (finSumR_eq_zero_iff q _ (fun c' => finSumR_nonneg q _ (fun d' => CQ.normSq_nonneg _))).mp hdiff0
    have heq_all : ∀ d : Fin q, phiMap (pottsK q a b) k A d = phiMap (pottsK q a b) k A c := by
      intro d
      have hrow := (finSumR_eq_zero_iff q _ (fun d' => CQ.normSq_nonneg _)).mp (hall d) c
      have hsub : phiMap (pottsK q a b) k A d - phiMap (pottsK q a b) k A c = 0 :=
        (CQ.normSq_eq_zero_iff _).mp hrow
      ext <;> have hre' := congrArg CQ.re hsub <;> have him' := congrArg CQ.im hsub <;>
        simp at hre' him' ⊢ <;> grind
    have hconst : finSum q (phiMap (pottsK q a b) k A) = CQ.ofRat (q : Rat) * phiMap (pottsK q a b) k A c := by
      rw [finSum_congr heq_all]
      exact finSum_const q _
    rw [hsumv0] at hconst
    have hqne : (q : Rat) ≠ 0 := by have := rat_nat_pos (by omega : 0 < q); grind
    ext <;> have hre' := congrArg CQ.re hconst <;> have him' := congrArg CQ.im hconst <;>
      simp at hre' him' ⊢ <;> grind
  · intro hphi
    rw [reflPairing_eq_kernelForm, potts_kernelForm_self]
    have h1 : finSumR q (fun c => CQ.normSq (phiMap (pottsK q a b) k A c)) = 0 := by
      rw [finSumR_congr (fun c => by rw [hphi c, normSq_zero_eq])]
      exact finSumR_zero q
    have h2 : finSum q (phiMap (pottsK q a b) k A) = 0 := by
      rw [finSum_congr hphi]
      exact finSum_zero q
    rw [h1, h2, normSq_zero_eq]
    ext <;> simp <;> grind

/-- **Theorem 6a (Critical `β = 0` Null-Space Characterization).**
    At `a = b > 0`, `⟨A, A⟩_m = 0 ↔ ∑_c (Φ_m A)(c) = 0`. -/
theorem potts_critical_zero_null_iff {q : Nat} {a : Rat} (ha : 0 < a) (k : Nat) (A : Obs q k) :
    reflPairing (pottsK q a a) k A A = 0 ↔ finSum q (phiMap (pottsK q a a) k A) = 0 := by
  rw [reflPairing_eq_kernelForm, potts_kernelForm_self]
  constructor
  · intro h
    have hre := congrArg CQ.re h
    simp only [CQ.ofRat_re, CQ.zero_re] at hre
    have hns : CQ.normSq (finSum q (phiMap (pottsK q a a) k A)) = 0 := by grind
    exact (CQ.normSq_eq_zero_iff _).mp hns
  · intro h
    rw [h, normSq_zero_eq]
    ext <;> simp <;> grind

/-- Explicit critical witness at `β = 0` (`q >= 2`): `+1` on state `0`, `-1` on state `1`, `0` elsewhere. -/
def critWitness {q : Nat} (k : Nat) : Obs q k :=
  fun (c, _) =>
    if c.val = 0 then 1
    else if c.val = 1 then -1
    else 0

/-- **Theorem 6b (Strict Enlargement of the Null Space at `β = 0` for all `q >= 2, m >= 1`).**
    `critWitness` has `Φ_m(critWitness)(0) = (q a)^k ≠ 0` yet `⟨critWitness, critWitness⟩_m = 0`. -/
theorem potts_critical_zero_strict_enlargement {q : Nat} (hq : 2 ≤ q) {a : Rat} (ha : 0 < a) (k : Nat) :
    phiMap (pottsK q a a) k (critWitness k) ⟨0, by omega⟩ ≠ 0 ∧
    reflPairing (pottsK q a a) k (critWitness k) (critWitness k) = 0 := by
  have hS : pottsRowSum q a a = (q : Rat) * a := by
    unfold pottsRowSum
    have hq' : (q : Rat) = ((q - 1 : Nat) : Rat) + 1 := by
      have : q = (q - 1) + 1 := by omega
      have hcast : (q : Rat) = (((q - 1) + 1 : Nat) : Rat) := by rw [← this]
      grind
    grind
  have hphi_eval : ∀ c : Fin q,
      phiMap (pottsK q a a) k (critWitness k) c =
      CQ.ofRat ((pottsRowSum q a a) ^ k) *
        (if c.val = 0 then 1 else if c.val = 1 then -1 else 0) := by
    intro c
    unfold phiMap critWitness
    rw [futureSum_mul_right, futureSum_ofRat, potts_halfWeight_sum (by omega) a a k c]
  constructor
  · rw [hphi_eval ⟨0, by omega⟩]
    simp only [ite_true, CQ.mul_one]
    intro h0
    have hre := CQ.ofRat_inj h0
    have hSpos : 0 < pottsRowSum q a a := by
      rw [hS]; exact Rat.mul_pos (rat_nat_pos (by omega)) ha
    have hpow := rat_pow_pos hSpos k
    grind
  · rw [potts_critical_zero_null_iff ha k]
    rw [finSum_congr hphi_eval, finSum_mul_left]
    have hsum0 : finSum q (fun c : Fin q => if c.val = 0 then (1 : CQ) else if c.val = 1 then -1 else 0) = 0 := by
      have hsplit : ∀ c : Fin q,
          (if c.val = 0 then (1 : CQ) else if c.val = 1 then -1 else 0) =
          (if c = ⟨0, by omega⟩ then (1 : CQ) else 0) +
          (if c = ⟨1, by omega⟩ then (-1 : CQ) else 0) := by
        intro c
        by_cases h0 : c = ⟨0, by omega⟩
        · subst h0; simp [CQ.add_zero]
        · have hv0 : c.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          by_cases h1 : c = ⟨1, by omega⟩
          · subst h1; simp [CQ.zero_add]
          · have hv1 : c.val ≠ 1 := fun hv => h1 (Fin.ext hv)
            simp [h0, h1, hv0, hv1, CQ.add_zero]
      rw [finSum_congr hsplit, finSum_add,
          finSum_delta ⟨0, by omega⟩ (fun _ => (1 : CQ)),
          finSum_delta ⟨1, by omega⟩ (fun _ => (-1 : CQ)),
          CQ.add_neg_cancel]
    rw [hsum0, CQ.mul_zero]

/-- Constant future trajectory `(c, c, ..., c)`. -/
def constFuture {q : Nat} (c : Fin q) : (k : Nat) → Future q k
  | 0 => ()
  | k + 1 => (c, constFuture c k)

theorem halfWeight_constFuture_potts {q : Nat} (a b : Rat) (c : Fin q) (k : Nat) :
    halfWeight (pottsK q a b) k c (constFuture c k) = a ^ k := by
  induction k with
  | zero =>
    simp only [halfWeight]
    grind
  | succ k ih =>
    simp only [halfWeight, constFuture, pottsK, ite_true, ih]
    grind

/-- Explicit antiferromagnetic sharpness witness (`q >= 2, m >= 1`): pinned on constant futures
    at states `0` and `1` with opposite signs, normalized by `a^k`. -/
def antiferroWitness {q : Nat} (hq : 2 ≤ q) (a : Rat) (k : Nat) : Obs q k :=
  fun (c, y) =>
    if c = ⟨0, by omega⟩ then (if y = constFuture c k then CQ.ofRat (1 / a ^ k) else 0)
    else if c = ⟨1, by omega⟩ then (if y = constFuture c k then CQ.ofRat (-(1 / a ^ k)) else 0)
    else 0

/-- **Theorem 7 (Antiferromagnetic Reflection-Positivity Breakdown for all `q >= 2, m >= 1`).**
    For `0 < a < b`, `⟨A⁻, A⁻⟩_m = 2(a - b) < 0`. -/
theorem potts_antiferro_breakdown {q : Nat} (hq : 2 ≤ q) {a b : Rat}
    (ha : 0 < a) (hab : a < b) (k : Nat) :
    (reflPairing (pottsK q a b) k (antiferroWitness hq a k) (antiferroWitness hq a k)).re = 2 * (a - b) ∧
    (reflPairing (pottsK q a b) k (antiferroWitness hq a k) (antiferroWitness hq a k)).re < 0 := by
  have hak : a ^ k ≠ 0 := by have := rat_pow_pos ha k; grind
  have hphi : ∀ c : Fin q,
      phiMap (pottsK q a b) k (antiferroWitness hq a k) c =
      (if c = ⟨0, by omega⟩ then (1 : CQ) else 0) + (if c = ⟨1, by omega⟩ then (-1 : CQ) else 0) := by
    intro c
    unfold phiMap antiferroWitness
    by_cases h0 : c = ⟨0, by omega⟩
    · subst h0
      simp only [ite_true]
      have hne01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [hne01, ite_false, CQ.add_zero]
      have hcongr : ∀ y : Future q k,
          CQ.ofRat (halfWeight (pottsK q a b) k ⟨0, by omega⟩ y) *
            (if y = constFuture ⟨0, by omega⟩ k then CQ.ofRat (1 / a ^ k) else 0) =
          if y = constFuture ⟨0, by omega⟩ k then
            CQ.ofRat (halfWeight (pottsK q a b) k ⟨0, by omega⟩ y) * CQ.ofRat (1 / a ^ k) else 0 := by
        intro y; by_cases hy : y = constFuture ⟨0, by omega⟩ k <;> simp [hy, CQ.mul_zero]
      rw [futureSum_congr hcongr, futureSum_delta q k (constFuture ⟨0, by omega⟩ k),
          halfWeight_constFuture_potts]
      ext <;> simp <;> grind
    · by_cases h1 : c = ⟨1, by omega⟩
      · subst h1
        simp only [h0, ite_false, ite_true, CQ.zero_add]
        have hcongr : ∀ y : Future q k,
            CQ.ofRat (halfWeight (pottsK q a b) k ⟨1, by omega⟩ y) *
              (if y = constFuture ⟨1, by omega⟩ k then CQ.ofRat (-(1 / a ^ k)) else 0) =
            if y = constFuture ⟨1, by omega⟩ k then
              CQ.ofRat (halfWeight (pottsK q a b) k ⟨1, by omega⟩ y) * CQ.ofRat (-(1 / a ^ k)) else 0 := by
          intro y; by_cases hy : y = constFuture ⟨1, by omega⟩ k <;> simp [hy, CQ.mul_zero]
        rw [futureSum_congr hcongr, futureSum_delta q k (constFuture ⟨1, by omega⟩ k),
            halfWeight_constFuture_potts]
        ext <;> simp <;> grind
      · simp only [h0, h1, ite_false, CQ.add_zero]
        rw [futureSum_congr (fun _ => CQ.mul_zero _), futureSum_zero]
  rw [reflPairing_eq_kernelForm, potts_kernelForm_self]
  have hsumv : finSum q (phiMap (pottsK q a b) k (antiferroWitness hq a k)) = 0 := by
    rw [finSum_congr hphi, finSum_add,
        finSum_delta ⟨0, by omega⟩ (fun _ => (1 : CQ)),
        finSum_delta ⟨1, by omega⟩ (fun _ => (-1 : CQ)),
        CQ.add_neg_cancel]
  have hnorm : finSumR q (fun c => CQ.normSq (phiMap (pottsK q a b) k (antiferroWitness hq a k) c)) = 2 := by
    have hn : ∀ c : Fin q,
        CQ.normSq (phiMap (pottsK q a b) k (antiferroWitness hq a k) c) =
        (if c = ⟨0, by omega⟩ then (1 : Rat) else 0) + (if c = ⟨1, by omega⟩ then (1 : Rat) else 0) := by
      intro c
      rw [hphi c]
      by_cases h0 : c = ⟨0, by omega⟩
      · subst h0
        have hne : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        simp [hne, CQ.normSq, CQ.add_zero]
      · by_cases h1 : c = ⟨1, by omega⟩
        · subst h1; simp [h0, CQ.normSq, CQ.zero_add]; grind
        · simp [h0, h1, CQ.normSq, CQ.add_zero]
    rw [finSumR_congr hn, finSumR_add,
        finSumR_delta ⟨0, by omega⟩ (fun _ => (1 : Rat)),
        finSumR_delta ⟨1, by omega⟩ (fun _ => (1 : Rat))]
    grind
  rw [hsumv, hnorm, normSq_zero_eq]
  simp only [CQ.ofRat_re]
  constructor <;> grind

/-! ## Section 4: Constructive Right Inverse, Conditional-Expectation Splitting,
    and Complete Linearly Independent Null Basis of `ker Φ_m` -/

/-- Uniform (boundary-only) right inverse `R_m(v)(c, y) = S_q(a, b)^{-k} v_c`. -/
def rightInvUnif {q : Nat} (k : Nat) (a b : Rat) (v : Fin q → CQ) : Obs q k :=
  fun (c, _) => CQ.smulR (1 / (pottsRowSum q a b) ^ k) (v c)

/-- **Theorem 8 (Universal Surjectivity of `Φ_m` via Explicit Right Inverse `R_m`).** -/
theorem phiMap_rightInvUnif {q : Nat} (hq : 1 ≤ q) {a b : Rat}
    (hS : pottsRowSum q a b ≠ 0) (k : Nat) (v : Fin q → CQ) (c : Fin q) :
    phiMap (pottsK q a b) k (rightInvUnif k a b v) c = v c := by
  unfold phiMap rightInvUnif
  rw [futureSum_mul_right, futureSum_ofRat, potts_halfWeight_sum hq a b k c]
  have hSk : (pottsRowSum q a b) ^ k ≠ 0 := by
    induction k with
    | zero => grind
    | succ k ih =>
      have : (pottsRowSum q a b) ^ (k + 1) = (pottsRowSum q a b) ^ k * pottsRowSum q a b := by grind
      rw [this]; grind
  ext <;> simp <;> grind

/-- Canonical Markov conditional-expectation projection `P_m = R_m ∘ Φ_m`. -/
def condExpProj {q : Nat} (k : Nat) (a b : Rat) (A : Obs q k) : Obs q k :=
  rightInvUnif k a b (phiMap (pottsK q a b) k A)

/-- **Theorem 9 (Idempotency and Canonical Direct-Sum Splitting `A = P_m A + (A - P_m A)`).** -/
theorem condExpProj_idem_and_split {q : Nat} (hq : 1 ≤ q) {a b : Rat}
    (hS : pottsRowSum q a b ≠ 0) (k : Nat) (A : Obs q k) :
    (∀ p, condExpProj k a b (condExpProj k a b A) p = condExpProj k a b A p) ∧
    (∀ c, phiMap (pottsK q a b) k (fun p => A p - condExpProj k a b A p) c = 0) := by
  constructor
  · intro (c, y)
    change CQ.smulR (1 / (pottsRowSum q a b) ^ k) (phiMap (pottsK q a b) k (rightInvUnif k a b (phiMap (pottsK q a b) k A)) c) =
           CQ.smulR (1 / (pottsRowSum q a b) ^ k) (phiMap (pottsK q a b) k A c)
    rw [phiMap_rightInvUnif hq hS k (phiMap (pottsK q a b) k A) c]
  · intro c
    have hsub : (fun p => A p - condExpProj k a b A p) =
                (fun p => A p + CQ.ofRat (-1) * condExpProj k a b A p) := by
      funext p; ext <;> simp <;> grind
    rw [hsub, phiMap_add, phiMap_smul]
    unfold condExpProj
    rw [phiMap_rightInvUnif hq hS k (phiMap (pottsK q a b) k A) c]
    ext <;> simp <;> grind

/-- **Two-Point Cancellation Null Basis Element `N_{c, y}`** for arbitrary kernel `K`,
    alphabet size `q`, depth `k + 1`, boundary spin `c`, and future trajectory `y`. -/
def nullBasisElem {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (c : Fin q) (y : Future q k) : Obs q k :=
  fun (x₀, x) =>
    if x₀ = c then
      (if x = y then CQ.ofRat (halfWeight K k c (constFuture c k)) else 0) -
      (if x = constFuture c k then CQ.ofRat (halfWeight K k c y) else 0)
    else 0

/-- **Theorem 10a (`N_{c,y} ∈ ker Φ_m` for ALL kernels `K`, ALL parameters, ALL `c, y`).** -/
theorem phiMap_nullBasisElem {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (c : Fin q) (y : Future q k) (x₀ : Fin q) :
    phiMap K k (nullBasisElem K k c y) x₀ = 0 := by
  unfold phiMap nullBasisElem
  by_cases hx : x₀ = c
  · subst hx
    simp only [ite_true]
    have hsplit : ∀ x : Future q k,
        CQ.ofRat (halfWeight K k x₀ x) *
          ((if x = y then CQ.ofRat (halfWeight K k x₀ (constFuture x₀ k)) else 0) -
           (if x = constFuture x₀ k then CQ.ofRat (halfWeight K k x₀ y) else 0)) =
        (if x = y then CQ.ofRat (halfWeight K k x₀ x * halfWeight K k x₀ (constFuture x₀ k)) else 0) +
        (if x = constFuture x₀ k then CQ.ofRat (-(halfWeight K k x₀ x * halfWeight K k x₀ y)) else 0) := by
      intro x
      by_cases hxy : x = y
      · by_cases hxc : x = constFuture x₀ k
        · have h1 : (if x = y then CQ.ofRat (halfWeight K k x₀ (constFuture x₀ k)) else 0) = CQ.ofRat (halfWeight K k x₀ (constFuture x₀ k)) := by split <;> simp_all
          have h2 : (if x = constFuture x₀ k then CQ.ofRat (halfWeight K k x₀ y) else 0) = CQ.ofRat (halfWeight K k x₀ y) := by split <;> simp_all
          have h3 : (if x = y then CQ.ofRat (halfWeight K k x₀ x * halfWeight K k x₀ (constFuture x₀ k)) else 0) = CQ.ofRat (halfWeight K k x₀ x * halfWeight K k x₀ (constFuture x₀ k)) := by split <;> simp_all
          have h4 : (if x = constFuture x₀ k then CQ.ofRat (-(halfWeight K k x₀ x * halfWeight K k x₀ y)) else 0) = CQ.ofRat (-(halfWeight K k x₀ x * halfWeight K k x₀ y)) := by split <;> simp_all
          rw [h1, h2, h3, h4]; ext <;> simp <;> grind
        · have h1 : (if x = y then CQ.ofRat (halfWeight K k x₀ (constFuture x₀ k)) else 0) = CQ.ofRat (halfWeight K k x₀ (constFuture x₀ k)) := by split <;> simp_all
          have h2 : (if x = constFuture x₀ k then CQ.ofRat (halfWeight K k x₀ y) else 0) = 0 := by split <;> simp_all
          have h3 : (if x = y then CQ.ofRat (halfWeight K k x₀ x * halfWeight K k x₀ (constFuture x₀ k)) else 0) = CQ.ofRat (halfWeight K k x₀ x * halfWeight K k x₀ (constFuture x₀ k)) := by split <;> simp_all
          have h4 : (if x = constFuture x₀ k then CQ.ofRat (-(halfWeight K k x₀ x * halfWeight K k x₀ y)) else 0) = 0 := by split <;> simp_all
          rw [h1, h2, h3, h4]; ext <;> simp <;> grind
      · by_cases hxc : x = constFuture x₀ k
        · have h1 : (if x = y then CQ.ofRat (halfWeight K k x₀ (constFuture x₀ k)) else 0) = 0 := by split <;> simp_all
          have h2 : (if x = constFuture x₀ k then CQ.ofRat (halfWeight K k x₀ y) else 0) = CQ.ofRat (halfWeight K k x₀ y) := by split <;> simp_all
          have h3 : (if x = y then CQ.ofRat (halfWeight K k x₀ x * halfWeight K k x₀ (constFuture x₀ k)) else 0) = 0 := by split <;> simp_all
          have h4 : (if x = constFuture x₀ k then CQ.ofRat (-(halfWeight K k x₀ x * halfWeight K k x₀ y)) else 0) = CQ.ofRat (-(halfWeight K k x₀ x * halfWeight K k x₀ y)) := by split <;> simp_all
          rw [h1, h2, h3, h4]; ext <;> simp <;> grind
        · have h1 : (if x = y then CQ.ofRat (halfWeight K k x₀ (constFuture x₀ k)) else 0) = 0 := by split <;> simp_all
          have h2 : (if x = constFuture x₀ k then CQ.ofRat (halfWeight K k x₀ y) else 0) = 0 := by split <;> simp_all
          have h3 : (if x = y then CQ.ofRat (halfWeight K k x₀ x * halfWeight K k x₀ (constFuture x₀ k)) else 0) = 0 := by split <;> simp_all
          have h4 : (if x = constFuture x₀ k then CQ.ofRat (-(halfWeight K k x₀ x * halfWeight K k x₀ y)) else 0) = 0 := by split <;> simp_all
          rw [h1, h2, h3, h4]; ext <;> simp <;> grind
    rw [futureSum_congr hsplit, futureSum_add,
        futureSum_delta q k y, futureSum_delta q k (constFuture x₀ k)]
    ext <;> simp <;> grind
  · simp only [hx, ite_false]
    rw [futureSum_congr (fun _ => CQ.mul_zero _), futureSum_zero]

/-- **Theorem 10b (Unconditional Orthogonality: `⟨N_{c,y}, B⟩_m = 0` for ALL `K` and ALL `B`).** -/
theorem reflPairing_nullBasisElem_all {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (c : Fin q) (y : Future q k) (B : Obs q k) :
    reflPairing K k (nullBasisElem K k c y) B = 0 := by
  rw [reflPairing_eq_kernelForm]
  unfold kernelForm
  have h0 : ∀ b' : Fin q,
      finSum q (fun c' => CQ.conj (phiMap K k (nullBasisElem K k c y) b') *
        CQ.ofRat (K b' c') * phiMap K k B c') = 0 := by
    intro b'
    rw [finSum_congr (fun c' => by rw [phiMap_nullBasisElem, CQ.conj_zero, CQ.zero_mul, CQ.zero_mul])]
    exact finSum_zero q
  rw [finSum_congr h0]
  exact finSum_zero q

/-- **Theorem 10c (Non-Triviality of `ker Φ_m` for every `q >= 2` and every depth `m = k + 1 >= 2`).** -/
theorem nullBasisElem_ne_zero {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (c : Fin q) (y : Future q k)
    (hne : y ≠ constFuture c k) (hw : halfWeight K k c (constFuture c k) ≠ 0) :
    nullBasisElem K k c y (c, y) ≠ 0 := by
  unfold nullBasisElem
  simp only [ite_true, hne, ite_false]
  intro h0
  have hre := congrArg CQ.re h0
  simp at hre
  grind

/-- **Theorem 10d (Constructive Spanning of `ker Φ_m` by `{N_{c,y}}`).**
    Every `A ∈ ker Φ_m` expands EXACTLY as
    `A(x₀, x) = ∑_{c, y} (A(c, y) / W(c, 0_c)) * N_{c, y}(x₀, x)`. -/
theorem ker_phi_basis_expansion {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (hw : ∀ c : Fin q, halfWeight K k c (constFuture c k) ≠ 0)
    (A : Obs q k) (hA : ∀ c, phiMap K k A c = 0) (x₀ : Fin q) (x : Future q k) :
    finSum q (fun c =>
      futureSum q k (fun y =>
        CQ.smulR (1 / halfWeight K k c (constFuture c k)) (A (c, y)) *
        nullBasisElem K k c y (x₀, x))) = A (x₀, x) := by
  have houter : ∀ c : Fin q,
      futureSum q k (fun y =>
        CQ.smulR (1 / halfWeight K k c (constFuture c k)) (A (c, y)) *
        nullBasisElem K k c y (x₀, x)) =
      if c = x₀ then A (x₀, x) else 0 := by
    intro c
    by_cases hc : c = x₀
    · subst hc
      simp only [ite_true]
      unfold nullBasisElem
      simp only [ite_true]
      have hsplit : ∀ y : Future q k,
          CQ.smulR (1 / halfWeight K k c (constFuture c k)) (A (c, y)) *
            ((if x = y then CQ.ofRat (halfWeight K k c (constFuture c k)) else 0) -
             (if x = constFuture c k then CQ.ofRat (halfWeight K k c y) else 0)) =
          (if y = x then A (c, y) else 0) +
          (if x = constFuture c k then
            CQ.ofRat (-(1 / halfWeight K k c (constFuture c k))) * (CQ.ofRat (halfWeight K k c y) * A (c, y))
           else 0) := by
        intro y
        have hwc := hw c
        by_cases hxy : x = y
        · by_cases hxc : x = constFuture c k
          · have h1 : (if x = y then CQ.ofRat (halfWeight K k c (constFuture c k)) else 0) =
                      CQ.ofRat (halfWeight K k c (constFuture c k)) := by split <;> simp_all
            have h2 : (if x = constFuture c k then CQ.ofRat (halfWeight K k c y) else 0) =
                      CQ.ofRat (halfWeight K k c y) := by split <;> simp_all
            have h3 : (if y = x then A (c, y) else 0) = A (c, y) := by
              have hyx : y = x := hxy.symm; split <;> simp_all
            have h4 : (if x = constFuture c k then CQ.ofRat (-(1 / halfWeight K k c (constFuture c k))) * (CQ.ofRat (halfWeight K k c y) * A (c, y)) else 0) =
                      CQ.ofRat (-(1 / halfWeight K k c (constFuture c k))) * (CQ.ofRat (halfWeight K k c y) * A (c, y)) := by split <;> simp_all
            rw [h1, h2, h3, h4]; ext <;> simp <;> grind
          · have h1 : (if x = y then CQ.ofRat (halfWeight K k c (constFuture c k)) else 0) =
                      CQ.ofRat (halfWeight K k c (constFuture c k)) := by split <;> simp_all
            have h2 : (if x = constFuture c k then CQ.ofRat (halfWeight K k c y) else 0) = 0 := by split <;> simp_all
            have h3 : (if y = x then A (c, y) else 0) = A (c, y) := by
              have hyx : y = x := hxy.symm; split <;> simp_all
            have h4 : (if x = constFuture c k then CQ.ofRat (-(1 / halfWeight K k c (constFuture c k))) * (CQ.ofRat (halfWeight K k c y) * A (c, y)) else 0) = 0 := by split <;> simp_all
            rw [h1, h2, h3, h4]; ext <;> simp <;> grind
        · have hyx : y ≠ x := fun h => hxy h.symm
          by_cases hxc : x = constFuture c k
          · have h1 : (if x = y then CQ.ofRat (halfWeight K k c (constFuture c k)) else 0) = 0 := by split <;> simp_all
            have h2 : (if x = constFuture c k then CQ.ofRat (halfWeight K k c y) else 0) = CQ.ofRat (halfWeight K k c y) := by split <;> simp_all
            have h3 : (if y = x then A (c, y) else 0) = 0 := by split <;> simp_all
            have h4 : (if x = constFuture c k then CQ.ofRat (-(1 / halfWeight K k c (constFuture c k))) * (CQ.ofRat (halfWeight K k c y) * A (c, y)) else 0) =
                      CQ.ofRat (-(1 / halfWeight K k c (constFuture c k))) * (CQ.ofRat (halfWeight K k c y) * A (c, y)) := by split <;> simp_all
            rw [h1, h2, h3, h4]; ext <;> simp <;> grind
          · have h1 : (if x = y then CQ.ofRat (halfWeight K k c (constFuture c k)) else 0) = 0 := by split <;> simp_all
            have h2 : (if x = constFuture c k then CQ.ofRat (halfWeight K k c y) else 0) = 0 := by split <;> simp_all
            have h3 : (if y = x then A (c, y) else 0) = 0 := by split <;> simp_all
            have h4 : (if x = constFuture c k then CQ.ofRat (-(1 / halfWeight K k c (constFuture c k))) * (CQ.ofRat (halfWeight K k c y) * A (c, y)) else 0) = 0 := by split <;> simp_all
            rw [h1, h2, h3, h4]; ext <;> simp <;> grind
      rw [futureSum_congr hsplit, futureSum_add, futureSum_delta q k x]
      by_cases hxc : x = constFuture c k
      · simp only [hxc, ite_true]
        rw [futureSum_mul_left]
        have hphi0 : futureSum q k (fun y => CQ.ofRat (halfWeight K k c y) * A (c, y)) = 0 := hA c
        rw [hphi0, CQ.mul_zero, CQ.add_zero]
      · simp only [hxc, ite_false]
        rw [futureSum_zero, CQ.add_zero]
    · simp only [hc, ite_false]
      unfold nullBasisElem
      have hxc : x₀ ≠ c := fun h => hc h.symm
      simp only [hxc, ite_false]
      rw [futureSum_congr (fun _ => CQ.mul_zero _), futureSum_zero]
  rw [finSum_congr houter, finSum_delta x₀ (fun _ => A (x₀, x))]

/-- **Theorem 10e (Linear Independence of `{N_{c,y} : y ≠ constFuture c k}`).** -/
theorem nullBasis_linear_indep {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (hw : ∀ c : Fin q, halfWeight K k c (constFuture c k) ≠ 0)
    (α : Fin q → Future q k → CQ)
    (hdiag : ∀ c, α c (constFuture c k) = 0)
    (hzero : ∀ x₀ x,
      finSum q (fun c => futureSum q k (fun y => α c y * nullBasisElem K k c y (x₀, x))) = 0)
    (c₀ : Fin q) (y₀ : Future q k) (hne : y₀ ≠ constFuture c₀ k) :
    α c₀ y₀ = 0 := by
  have heval := hzero c₀ y₀
  have houter : ∀ c : Fin q,
      futureSum q k (fun y => α c y * nullBasisElem K k c y (c₀, y₀)) =
      if c = c₀ then α c₀ y₀ * CQ.ofRat (halfWeight K k c₀ (constFuture c₀ k)) else 0 := by
    intro c
    by_cases hc : c = c₀
    · subst hc
      simp only [ite_true]
      unfold nullBasisElem
      simp only [ite_true, hne, ite_false]
      have hinner : ∀ y : Future q k,
          α c y * ((if y₀ = y then CQ.ofRat (halfWeight K k c (constFuture c k)) else 0) - 0) =
          if y = y₀ then α c y * CQ.ofRat (halfWeight K k c (constFuture c k)) else 0 := by
        intro y
        by_cases hy : y = y₀
        · subst hy; simp only [ite_true]; ext <;> simp <;> grind
        · have hy' : y₀ ≠ y := fun h => hy h.symm
          simp only [hy, hy', ite_false]; ext <;> simp <;> grind
      rw [futureSum_congr hinner, futureSum_delta q k y₀]
    · simp only [hc, ite_false]
      unfold nullBasisElem
      have hxc : c₀ ≠ c := fun h => hc h.symm
      simp only [hxc, ite_false]
      rw [futureSum_congr (fun _ => CQ.mul_zero _), futureSum_zero]
  rw [finSum_congr houter, finSum_delta c₀] at heval
  have hwc := hw c₀
  have _ := hdiag c₀
  ext <;> have hre := congrArg CQ.re heval <;> have him := congrArg CQ.im heval <;>
    simp at hre him ⊢ <;> grind

/-! ## Section 5: Depth Inclusion, Temporal Shift Intertwining, Null-Space Invariance,
    and Normalized Inductive-Limit Compatibility -/

/-- Drop the outermost future spin: `Future q (k + 1) → Future q k`. -/
def dropLast {q : Nat} : (k : Nat) → Future q (k + 1) → Future q k
  | 0, (_, ()) => ()
  | k + 1, (x₁, y') => (x₁, dropLast k y')

/-- Depth-inclusion embedding `ι_{m, m+1} : Obs q k → Obs q (k + 1)`
    (forgetting the newest far-future spin). -/
def depthEmbed {q k : Nat} (A : Obs q k) : Obs q (k + 1) :=
  fun (x₀, y) => A (x₀, dropLast k y)

/-- One-step temporal shift `τ : Obs q k → Obs q (k + 1)`
    shifting an `m`-slice observable forward by one time step: `(τ A)(x₀, (x₁, y')) = A(x₁, y')`. -/
def timeShift {q k : Nat} (A : Obs q k) : Obs q (k + 1) :=
  fun (_, (x₁, y')) => A (x₁, y')

/-- **Theorem 11a (Exact Commutativity of Temporal Shift and Depth Inclusion).**
    `τ (ι A) = ι (τ A)` definitionally for every `q, k, A`, enabling `τ` to lift
    unambiguously to an endomorphism of the inductive-limit algebra `A_+ = lim_m A_m`. -/
theorem timeShift_depthEmbed_comm {q k : Nat} (A : Obs q k) :
    timeShift (depthEmbed A) = depthEmbed (timeShift A) := by
  funext ⟨_, ⟨_, _⟩⟩
  rfl

/-- **Theorem 11 (General Shift-Transfer Intertwining for ANY kernel `K`, ANY `q, m`).**
    `(Φ_{m+1}(τ A))(x₀) = ∑_{x₁} K(x₀, x₁) (Φ_m A)(x₁)`. -/
theorem phiMap_timeShift {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (A : Obs q k) (x₀ : Fin q) :
    phiMap K (k + 1) (timeShift A) x₀ =
    finSum q (fun x₁ => CQ.ofRat (K x₀ x₁) * phiMap K k A x₁) := by
  unfold phiMap timeShift
  simp only [futureSum, halfWeight]
  apply finSum_congr
  intro x₁
  rw [← futureSum_mul_left]
  apply futureSum_congr
  intro y'
  rw [CQ.ofRat_mul_ofRat, CQ.mul_assoc]

/-- **Theorem 12 (Temporal-Shift Invariance of `ker Φ` for ANY kernel `K`, ANY `q, m`).** -/
theorem timeShift_preserves_ker_phi {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (A : Obs q k) (hA : ∀ c, phiMap K k A c = 0) (x₀ : Fin q) :
    phiMap K (k + 1) (timeShift A) x₀ = 0 := by
  rw [phiMap_timeShift]
  rw [finSum_congr (fun x₁ => by rw [hA x₁, CQ.mul_zero])]
  exact finSum_zero q

/-- **Theorem 13 (General Perron-Weighted Depth-Inclusion Intertwining).**
    If `ψ` is a right eigenvector of `K` with eigenvalue `λ` (`∑_j K(i, j) ψ(j) = λ ψ(i)`),
    then `Φ_{m+1}^(ψ)(ι A) = λ · Φ_m^(ψ)(A)` for EVERY `m = k + 1` and EVERY `A`. -/
theorem perron_depthEmbed_intertwines {q : Nat} (K : Fin q → Fin q → Rat)
    (psi : Fin q → Rat) (lam : Rat)
    (heig : ∀ i : Fin q, finSumR q (fun j => K i j * psi j) = lam * psi i)
    (k : Nat) (A : Obs q k) (c : Fin q) :
    phiMapPsi K psi (k + 1) (depthEmbed A) c = CQ.smulR lam (phiMapPsi K psi k A c) := by
  induction k generalizing c with
  | zero =>
    unfold phiMapPsi depthEmbed dropLast
    simp only [futureSum, halfWeightPsi]
    have hsum : finSum q (fun x₁ => CQ.ofRat (K c x₁ * psi x₁)) = CQ.ofRat (lam * psi c) := by
      rw [finSum_ofRat, heig c]
    rw [finSum_mul_right (f := fun x₁ => CQ.ofRat (K c x₁ * psi x₁)) (c := A (c, ())), hsum]
    ext <;> simp <;> grind
  | succ k ih =>
    have hLHS : phiMapPsi K psi (k + 2) (depthEmbed A) c =
        finSum q (fun x₁ =>
          CQ.ofRat (K c x₁) *
          phiMapPsi K psi (k + 1) (depthEmbed (fun (d, y'') => A (c, (d, y'')))) x₁) := by
      unfold phiMapPsi depthEmbed
      change finSum q (fun x₁ => futureSum q (k + 1) (fun y' =>
        CQ.ofRat (K c x₁ * halfWeightPsi K psi (k + 1) x₁ y') * A (c, (x₁, dropLast k y')))) = _
      apply finSum_congr
      intro x₁
      rw [← futureSum_mul_left]
      apply futureSum_congr
      intro y'
      rw [CQ.ofRat_mul_ofRat, CQ.mul_assoc]
    have hRHS : phiMapPsi K psi (k + 1) A c =
        finSum q (fun x₁ =>
          CQ.ofRat (K c x₁) *
          phiMapPsi K psi k (fun (d, y'') => A (c, (d, y''))) x₁) := by
      unfold phiMapPsi
      change finSum q (fun x₁ => futureSum q k (fun y'' =>
        CQ.ofRat (K c x₁ * halfWeightPsi K psi k x₁ y'') * A (c, (x₁, y'')))) = _
      apply finSum_congr
      intro x₁
      rw [← futureSum_mul_left]
      apply futureSum_congr
      intro y''
      rw [CQ.ofRat_mul_ofRat, CQ.mul_assoc]
    rw [hLHS, hRHS]
    have hstep : ∀ x₁ : Fin q,
        CQ.ofRat (K c x₁) * phiMapPsi K psi (k + 1) (depthEmbed (fun (d, y'') => A (c, (d, y'')))) x₁ =
        CQ.ofRat lam * (CQ.ofRat (K c x₁) * phiMapPsi K psi k (fun (d, y'') => A (c, (d, y''))) x₁) := by
      intro x₁
      rw [ih (fun (d, y'') => A (c, (d, y''))) x₁]
      ext <;> simp <;> grind
    rw [finSum_congr hstep, finSum_mul_left]
    ext <;> simp <;> grind

/-- **Theorem 13b (Perron-Weighted Null-Space Preservation under Depth Inclusion).** -/
theorem perron_depthEmbed_preserves_ker {q : Nat} (K : Fin q → Fin q → Rat)
    (psi : Fin q → Rat) (lam : Rat)
    (heig : ∀ i : Fin q, finSumR q (fun j => K i j * psi j) = lam * psi i)
    (k : Nat) (A : Obs q k) (hA : ∀ c, phiMapPsi K psi k A c = 0) (c : Fin q) :
    phiMapPsi K psi (k + 1) (depthEmbed A) c = 0 := by
  rw [perron_depthEmbed_intertwines K psi lam heig k A c, hA c]
  ext <;> simp

/-- Specialization: `halfWeight` equals `halfWeightPsi` with constant vector `ψ = 1`. -/
theorem halfWeight_eq_halfWeightPsi_one {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (c : Fin q) (y : Future q k) :
    halfWeight K k c y = halfWeightPsi K (fun _ => 1) k c y := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    cases y with
    | mk x₁ y' =>
      simp only [halfWeight, halfWeightPsi, ih x₁ y']

theorem phiMap_eq_phiMapPsi_one {q : Nat} (K : Fin q → Fin q → Rat) (k : Nat)
    (A : Obs q k) (c : Fin q) :
    phiMap K k A c = phiMapPsi K (fun _ => 1) k A c := by
  unfold phiMap phiMapPsi
  apply futureSum_congr
  intro y
  rw [halfWeight_eq_halfWeightPsi_one]

/-- **Theorem 14a (Potts Depth-Inclusion Intertwining `Φ_{m+1}(ι A) = S · Φ_m(A)`).** -/
theorem phiMap_depthEmbed_potts {q : Nat} (hq : 1 ≤ q) (a b : Rat) (k : Nat)
    (A : Obs q k) (c : Fin q) :
    phiMap (pottsK q a b) (k + 1) (depthEmbed A) c =
    CQ.smulR (pottsRowSum q a b) (phiMap (pottsK q a b) k A c) := by
  rw [phiMap_eq_phiMapPsi_one, phiMap_eq_phiMapPsi_one]
  apply perron_depthEmbed_intertwines (pottsK q a b) (fun _ => 1) (pottsRowSum q a b)
  intro i
  have h1 : finSumR q (fun j => pottsK q a b i j * 1) = finSumR q (fun j => pottsK q a b i j) := by
    apply finSumR_congr; intro j; grind
  rw [h1, pottsK_row_sum hq a b i]; grind

/-- Normalized Gibbs probability reflected pairing `⟨A, B⟩_m = Z_{2m}^{-1} reflPairing`. -/
def normPairing {q : Nat} (k : Nat) (a b : Rat) (A B : Obs q k) : CQ :=
  CQ.smulR (1 / partitionZ (pottsK q a b) k) (reflPairing (pottsK q a b) k A B)

/-- Depth-normalized reconstruction map `Φ̂_m = S^{-k} Φ_m`. -/
def normPhi {q : Nat} (k : Nat) (a b : Rat) (A : Obs q k) (c : Fin q) : CQ :=
  CQ.smulR (1 / (pottsRowSum q a b) ^ k) (phiMap (pottsK q a b) k A c)

/-- **Theorem 14b (Exact Depth-Invariance of `Φ̂_m` and the Normalized Gibbs Pairing).**
    `Φ̂_{m+1}(ι A) = Φ̂_m(A)` and `⟨ι A, ι B⟩_{m+1} = ⟨A, B⟩_m`. -/
theorem normPairing_depth_invariant {q : Nat} (hq : 1 ≤ q) {a b : Rat}
    (hS : 0 < pottsRowSum q a b) (k : Nat) (A B : Obs q k) :
    (∀ c, normPhi (k + 1) a b (depthEmbed A) c = normPhi k a b A c) ∧
    normPairing (k + 1) a b (depthEmbed A) (depthEmbed B) = normPairing k a b A B := by
  have hSne : pottsRowSum q a b ≠ 0 := by grind
  have hSk : (pottsRowSum q a b) ^ k ≠ 0 := by have := rat_pow_pos hS k; grind
  have hnormPhi : ∀ X : Obs q k, ∀ c : Fin q,
      normPhi (k + 1) a b (depthEmbed X) c = normPhi k a b X c := by
    intro X c
    unfold normPhi
    rw [phiMap_depthEmbed_potts hq a b k X c]
    have hp : (pottsRowSum q a b) ^ (k + 1) = (pottsRowSum q a b) ^ k * pottsRowSum q a b := by grind
    rw [hp]
    ext <;> simp <;> grind
  constructor
  · exact hnormPhi A
  · unfold normPairing
    rw [reflPairing_eq_kernelForm, reflPairing_eq_kernelForm]
    rw [potts_partition_exact hq a b (k + 1), potts_partition_exact hq a b k]
    have hscale : kernelForm (pottsK q a b) (phiMap (pottsK q a b) (k + 1) (depthEmbed A))
                  (phiMap (pottsK q a b) (k + 1) (depthEmbed B)) =
                  CQ.ofRat (pottsRowSum q a b * pottsRowSum q a b) *
                  kernelForm (pottsK q a b) (phiMap (pottsK q a b) k A) (phiMap (pottsK q a b) k B) := by
      unfold kernelForm
      rw [← finSum_mul_left]
      apply finSum_congr; intro b'
      rw [← finSum_mul_left]
      apply finSum_congr; intro c'
      rw [phiMap_depthEmbed_potts hq a b k A b', phiMap_depthEmbed_potts hq a b k B c']
      ext <;> simp <;> grind
    rw [hscale]
    have hpow : (pottsRowSum q a b) ^ (2 * (k + 1) + 1) =
                (pottsRowSum q a b) ^ (2 * k + 1) * (pottsRowSum q a b * pottsRowSum q a b) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h1]
      have h2 : (pottsRowSum q a b) ^ ((2 * k + 1) + 2) =
                (pottsRowSum q a b) ^ (2 * k + 1) * (pottsRowSum q a b * pottsRowSum q a b) := by grind
      exact h2
    rw [hpow]
    have hqne : (q : Rat) ≠ 0 := by have := rat_nat_pos (by omega : 0 < q); grind
    have hpne : (pottsRowSum q a b) ^ (2 * k + 1) ≠ 0 := by
      have := rat_pow_pos hS (2 * k + 1); grind
    ext <;> simp <;> grind

/-- **Theorem 14c (Symmetry of the Temporal Shift `τ` on the Normalized Gibbs Pairing).**
    `⟨τ A, ι B⟩_{m+1} = ⟨ι A, τ B⟩_{m+1}`. -/
theorem timeShift_symmetric_norm {q : Nat} (hq : 1 ≤ q) (a b : Rat) (k : Nat) (A B : Obs q k) :
    normPairing (k + 1) a b (timeShift A) (depthEmbed B) =
    normPairing (k + 1) a b (depthEmbed A) (timeShift B) := by
  unfold normPairing
  congr 1
  rw [reflPairing_eq_kernelForm, reflPairing_eq_kernelForm]
  unfold kernelForm
  let u := phiMap (pottsK q a b) k A
  let v := phiMap (pottsK q a b) k B
  let S := CQ.ofRat (pottsRowSum q a b)
  have hL : finSum q (fun b' => finSum q (fun c' =>
      CQ.conj (phiMap (pottsK q a b) (k + 1) (timeShift A) b') *
      CQ.ofRat (pottsK q a b b' c') *
      phiMap (pottsK q a b) (k + 1) (depthEmbed B) c')) =
      finSum q (fun i => finSum q (fun j => finSum q (fun m =>
        S * (CQ.conj (u i) * CQ.ofRat (pottsK q a b i m * pottsK q a b m j) * v j)))) := by
    have hstep1 : ∀ m : Fin q,
        finSum q (fun j =>
          CQ.conj (phiMap (pottsK q a b) (k + 1) (timeShift A) m) *
          CQ.ofRat (pottsK q a b m j) *
          phiMap (pottsK q a b) (k + 1) (depthEmbed B) j) =
        finSum q (fun j => finSum q (fun i =>
          S * (CQ.conj (u i) * CQ.ofRat (pottsK q a b i m * pottsK q a b m j) * v j))) := by
      intro m
      apply finSum_congr; intro j
      rw [phiMap_timeShift, phiMap_depthEmbed_potts hq a b k B j, finSum_conj,
          ← finSum_mul_right, ← finSum_mul_right]
      apply finSum_congr; intro i
      rw [pottsK_symm q a b m i, CQ.conj_mul, CQ.conj_ofRat]
      change CQ.ofRat (pottsK q a b i m) * CQ.conj (u i) * CQ.ofRat (pottsK q a b m j) *
             CQ.smulR (pottsRowSum q a b) (v j) =
             S * (CQ.conj (u i) * CQ.ofRat (pottsK q a b i m * pottsK q a b m j) * v j)
      dsimp [S]; ext <;> simp <;> grind
    rw [finSum_congr hstep1]
    have hsw1 : ∀ m : Fin q,
        finSum q (fun j => finSum q (fun i =>
          S * (CQ.conj (u i) * CQ.ofRat (pottsK q a b i m * pottsK q a b m j) * v j))) =
        finSum q (fun i => finSum q (fun j =>
          S * (CQ.conj (u i) * CQ.ofRat (pottsK q a b i m * pottsK q a b m j) * v j))) :=
      fun m => finSum_swap q q _
    rw [finSum_congr hsw1, finSum_swap]
    apply finSum_congr; intro i
    exact finSum_swap q q _
  have hR : finSum q (fun i => finSum q (fun m =>
      CQ.conj (phiMap (pottsK q a b) (k + 1) (depthEmbed A) i) *
      CQ.ofRat (pottsK q a b i m) *
      phiMap (pottsK q a b) (k + 1) (timeShift B) m)) =
      finSum q (fun i => finSum q (fun j => finSum q (fun m =>
        S * (CQ.conj (u i) * CQ.ofRat (pottsK q a b i m * pottsK q a b m j) * v j)))) := by
    apply finSum_congr; intro i
    rw [finSum_swap]
    apply finSum_congr; intro m
    rw [phiMap_timeShift, phiMap_depthEmbed_potts hq a b k A i, ← finSum_mul_left]
    apply finSum_congr; intro j
    change CQ.conj (CQ.smulR (pottsRowSum q a b) (u i)) * CQ.ofRat (pottsK q a b i m) *
           (CQ.ofRat (pottsK q a b m j) * v j) =
           S * (CQ.conj (u i) * CQ.ofRat (pottsK q a b i m * pottsK q a b m j) * v j)
    dsimp [S]; ext <;> simp <;> grind
  rw [hL, hR]

/-! ## Section 6: Certified Direct GNS Quotient Structure, Bijection by `Φ̂_m`,
    Exact Orthogonal Isometry, Unweighted Unitary Isometry, and Transfer Contraction -/

/-- The normalized Potts reflection pairing bundled as a certified `HermitianPSD` form. -/
def pottsHermitianPSD {q : Nat} (hq : 1 ≤ q) (k : Nat) {a b : Rat}
    (hab : b ≤ a) (hS : 0 < pottsRowSum q a b) : HermitianPSD (obsSpace q k) where
  pair := normPairing k a b
  conj_symm := fun A B => by
    unfold normPairing
    rw [reflPairing_eq_kernelForm, reflPairing_eq_kernelForm,
        kernelForm_conj_symm (pottsK q a b) (pottsK_symm q a b)]
    ext <;> simp <;> grind
  add_right := fun A B C => by
    unfold normPairing obsSpace
    dsimp only
    rw [reflPairing_eq_kernelForm, reflPairing_eq_kernelForm, reflPairing_eq_kernelForm]
    have hphi : phiMap (pottsK q a b) k (fun p => B p + C p) =
                fun c => phiMap (pottsK q a b) k B c + phiMap (pottsK q a b) k C c :=
      funext (phiMap_add (pottsK q a b) k B C)
    rw [hphi, kernelForm_add_right]
    ext <;> simp <;> grind
  smul_right := fun A z B => by
    unfold normPairing obsSpace
    dsimp only
    rw [reflPairing_eq_kernelForm, reflPairing_eq_kernelForm]
    have hphi : phiMap (pottsK q a b) k (fun p => z * B p) =
                fun c => z * phiMap (pottsK q a b) k B c :=
      funext (phiMap_smul (pottsK q a b) k z B)
    rw [hphi, kernelForm_smul_right]
    ext <;> simp <;> grind
  self_im_zero := fun A => by
    unfold normPairing
    rw [reflPairing_eq_kernelForm, potts_kernelForm_self]
    simp
  self_nonneg := fun A => by
    unfold normPairing
    simp only [CQ.smulR_re]
    have hZ := potts_partition_pos hq hS k
    have hrp := potts_reflection_positivity hq hab (by grind) k A
    exact Rat.mul_nonneg (by have := rat_inv_pos hZ; grind) hrp

/-- Induced map `GNSQuot → (Fin q → CQ)` defined BY `normPhi` ITSELF via `Quot.lift`. -/
def gnsQuotToPhys {q : Nat} (hq : 1 ≤ q) (k : Nat) {a b : Rat}
    (hab : b < a) (hS : 0 < pottsRowSum q a b) :
    (pottsHermitianPSD hq k (by grind) hS).GNSQuot → (Fin q → CQ) :=
  Quot.lift (normPhi k a b) fun A B hAB => by
    have hrad : (pottsHermitianPSD hq k (by grind) hS).InRadical ((obsSpace q k).add A ((obsSpace q k).neg B)) := hAB
    have hiso : (pottsHermitianPSD hq k (by grind) hS).IsIsotropic ((obsSpace q k).add A ((obsSpace q k).neg B)) :=
      ((pottsHermitianPSD hq k (by grind) hS).isotropic_iff_radical _).mpr hrad
    unfold HermitianPSD.IsIsotropic pottsHermitianPSD normPairing at hiso
    simp only at hiso
    have hZ := potts_partition_pos hq hS k
    have hZne : partitionZ (pottsK q a b) k ≠ 0 := by grind
    have hiso' : CQ.smulR (1 / partitionZ (pottsK q a b) k)
        (reflPairing (pottsK q a b) k (fun p => A p + -B p) (fun p => A p + -B p)) = 0 := hiso
    have hrefl0 : reflPairing (pottsK q a b) k (fun p => A p + -B p) (fun p => A p + -B p) = 0 := by
      ext <;> have hre := congrArg CQ.re hiso' <;> have him := congrArg CQ.im hiso' <;>
        simp at hre him ⊢ <;> grind
    have hphi0 := (potts_null_iff_ker_phi hq hab hS k _).mp hrefl0
    funext c
    have hadd := hphi0 c
    have hneg : (fun p => A p + -B p) = (fun p => A p + CQ.ofRat (-1) * B p) := by
      funext p; ext <;> simp <;> grind
    rw [hneg, phiMap_add, phiMap_smul] at hadd
    unfold normPhi
    ext <;> have hre := congrArg CQ.re hadd <;> have him := congrArg CQ.im hadd <;>
      simp at hre him ⊢ <;> grind

/-- **Theorem 15 (Bijective GNS Quotient Equivalence Induced BY `Φ̂_m` ITSELF).**
    The map `gnsQuotToPhys : GNSQuot → (Fin q → CQ)` induced by `Φ̂_m` is both injective and surjective. -/
theorem gnsQuot_bijective_by_phi {q : Nat} (hq : 1 ≤ q) (k : Nat) {a b : Rat}
    (hab : b < a) (hS : 0 < pottsRowSum q a b) :
    (∀ u v, gnsQuotToPhys hq k hab hS u = gnsQuotToPhys hq k hab hS v → u = v) ∧
    (∀ w : Fin q → CQ, ∃ u, gnsQuotToPhys hq k hab hS u = w) := by
  let F := pottsHermitianPSD hq k (by grind : b ≤ a) hS
  have hSk : (pottsRowSum q a b) ^ k ≠ 0 := by have := rat_pow_pos hS k; grind
  constructor
  · intro u v huv
    refine Quot.ind (β := fun u => gnsQuotToPhys hq k hab hS u = gnsQuotToPhys hq k hab hS v → u = v)
      (fun A => ?_) u huv
    refine Quot.ind (β := fun v => gnsQuotToPhys hq k hab hS (F.gnsMk A) = gnsQuotToPhys hq k hab hS v → F.gnsMk A = v)
      (fun B h => ?_) v
    apply Quot.sound
    show F.InRadical ((obsSpace q k).add A ((obsSpace q k).neg B))
    rw [← F.isotropic_iff_radical]
    unfold HermitianPSD.IsIsotropic
    change normPairing k a b (fun p => A p + -B p) (fun p => A p + -B p) = 0
    unfold normPairing
    have hphi0 : ∀ c, phiMap (pottsK q a b) k (fun p => A p + -B p) c = 0 := by
      intro c
      have hc := congrFun h c
      change normPhi k a b A c = normPhi k a b B c at hc
      unfold normPhi at hc
      have hneg : (fun p => A p + -B p) = (fun p => A p + CQ.ofRat (-1) * B p) := by
        funext p; ext <;> simp <;> grind
      rw [hneg, phiMap_add, phiMap_smul]
      ext <;> have hre := congrArg CQ.re hc <;> have him := congrArg CQ.im hc <;>
        simp at hre him ⊢ <;> grind
    rw [(potts_null_iff_ker_phi hq hab hS k _).mpr hphi0]
    ext <;> simp
  · intro w
    refine ⟨F.gnsMk (fun (c, _) => w c), ?_⟩
    funext c
    change normPhi k a b (fun (c', _) => w c') c = w c
    unfold normPhi phiMap
    rw [futureSum_mul_right, futureSum_ofRat, potts_halfWeight_sum hq a b k c]
    ext <;> simp <;> grind

/-- Mean component `v̄ = (1/q) ∑_c v_c` of a boundary vector `v : Fin q → CQ`. -/
def vecMean {q : Nat} (v : Fin q → CQ) : CQ := CQ.smulR (1 / (q : Rat)) (finSum q v)

/-- Fluctuation component `v⊥_c = v_c - v̄`. -/
def vecFluct {q : Nat} (v : Fin q → CQ) (c : Fin q) : CQ := v c - vecMean v

/-- Potts spectral ratio `r_q(a, b) = (a - b) / (a + (q - 1)b)`. -/
def pottsRatio (q : Nat) (a b : Rat) : Rat := (a - b) / pottsRowSum q a b

/-- **Theorem 16 (Exact Orthogonal Isometric Inner Product on `GNSQuot` for all `q >= 1, m >= 1`).**
    `⟨u, v⟩_GNS = conj(ū) v̄ + (r_q / q) ∑_c conj(u⊥_c) v⊥_c`,
    where `u_phys = gnsQuotToPhys u`, `v_phys = gnsQuotToPhys v`. -/
theorem gnsQuot_isometry_orthogonal {q : Nat} (hq : 1 ≤ q) (k : Nat) {a b : Rat}
    (hab : b < a) (hS : 0 < pottsRowSum q a b)
    (u v : (pottsHermitianPSD hq k (by grind) hS).GNSQuot) :
    (pottsHermitianPSD hq k (by grind) hS).gnsInner u v =
    CQ.conj (vecMean (gnsQuotToPhys hq k hab hS u)) * vecMean (gnsQuotToPhys hq k hab hS v) +
    CQ.ofRat (pottsRatio q a b / (q : Rat)) *
      finSum q (fun c => CQ.conj (vecFluct (gnsQuotToPhys hq k hab hS u) c) *
                         vecFluct (gnsQuotToPhys hq k hab hS v) c) := by
  let F := pottsHermitianPSD hq k (by grind : b ≤ a) hS
  refine Quot.ind (β := fun u =>
    F.gnsInner u v =
    CQ.conj (vecMean (gnsQuotToPhys hq k hab hS u)) * vecMean (gnsQuotToPhys hq k hab hS v) +
    CQ.ofRat (pottsRatio q a b / (q : Rat)) *
      finSum q (fun c => CQ.conj (vecFluct (gnsQuotToPhys hq k hab hS u) c) *
                         vecFluct (gnsQuotToPhys hq k hab hS v) c)) (fun A => ?_) u
  refine Quot.ind (β := fun v =>
    F.gnsInner (F.gnsMk A) v =
    CQ.conj (vecMean (gnsQuotToPhys hq k hab hS (F.gnsMk A))) * vecMean (gnsQuotToPhys hq k hab hS v) +
    CQ.ofRat (pottsRatio q a b / (q : Rat)) *
      finSum q (fun c => CQ.conj (vecFluct (gnsQuotToPhys hq k hab hS (F.gnsMk A)) c) *
                         vecFluct (gnsQuotToPhys hq k hab hS v) c)) (fun B => ?_) v
  change normPairing k a b A B = _
  let x := normPhi k a b A
  let y := normPhi k a b B
  change normPairing k a b A B =
    CQ.conj (vecMean x) * vecMean y +
    CQ.ofRat (pottsRatio q a b / (q : Rat)) * finSum q (fun c => CQ.conj (vecFluct x c) * vecFluct y c)
  have hqne : (q : Rat) ≠ 0 := by have := rat_nat_pos (by omega : 0 < q); grind
  have hSne : pottsRowSum q a b ≠ 0 := by grind
  have hSk : (pottsRowSum q a b) ^ k ≠ 0 := by have := rat_pow_pos hS k; grind
  have hnorm_eq : normPairing k a b A B = CQ.smulR (1 / ((q : Rat) * pottsRowSum q a b)) (kernelForm (pottsK q a b) x y) := by
    unfold normPairing
    rw [reflPairing_eq_kernelForm, potts_partition_exact hq a b k]
    have hkscale : kernelForm (pottsK q a b) x y =
        CQ.smulR (1 / ((pottsRowSum q a b) ^ k * (pottsRowSum q a b) ^ k))
          (kernelForm (pottsK q a b) (phiMap (pottsK q a b) k A) (phiMap (pottsK q a b) k B)) := by
      unfold kernelForm x y normPhi
      have hpull : ∀ (r : Rat) (n : Nat) (f : Fin n → CQ),
          finSum n (fun i => CQ.smulR r (f i)) = CQ.smulR r (finSum n f) := by
        intro r n f
        rw [finSum_congr (fun i => (CQ.ofRat_mul r (f i)).symm), finSum_mul_left, CQ.ofRat_mul]
      rw [← hpull]
      apply finSum_congr; intro b'
      rw [← hpull]
      apply finSum_congr; intro c'
      ext <;> simp <;> grind
    rw [hkscale]
    have hpow : (pottsRowSum q a b) ^ (2 * k + 1) =
                (pottsRowSum q a b) ^ k * (pottsRowSum q a b) ^ k * pottsRowSum q a b := by
      have h1 : 2 * k + 1 = k + k + 1 := by omega
      rw [h1]
      have hadd : ∀ m n : Nat, (pottsRowSum q a b) ^ (m + n) =
          (pottsRowSum q a b) ^ m * (pottsRowSum q a b) ^ n := by
        intro m n
        induction n with
        | zero => simp
        | succ n ihn =>
          have : m + (n + 1) = (m + n) + 1 := by omega
          rw [this]
          have h1' : (pottsRowSum q a b) ^ ((m + n) + 1) = (pottsRowSum q a b) ^ (m + n) * pottsRowSum q a b := by grind
          have h2' : (pottsRowSum q a b) ^ (n + 1) = (pottsRowSum q a b) ^ n * pottsRowSum q a b := by grind
          rw [h1', ihn, h2']; grind
      rw [hadd (k + k) 1, hadd k k]
      have hp1 : (pottsRowSum q a b) ^ 1 = pottsRowSum q a b := by grind
      rw [hp1]
    rw [hpow]
    ext <;> simp <;> grind
  have hkxy : kernelForm (pottsK q a b) x y =
      CQ.ofRat (a - b) * finSum q (fun c => CQ.conj (x c) * y c) +
      CQ.ofRat b * (CQ.conj (finSum q x) * finSum q y) := by
    unfold kernelForm
    have hsplit : ∀ b' : Fin q,
        finSum q (fun c' => CQ.conj (x b') * CQ.ofRat (pottsK q a b b' c') * y c') =
        CQ.ofRat (a - b) * (CQ.conj (x b') * y b') + CQ.ofRat b * (CQ.conj (x b') * finSum q y) := by
      intro b'
      have hterm : ∀ c' : Fin q,
          CQ.conj (x b') * CQ.ofRat (pottsK q a b b' c') * y c' =
          (if c' = b' then CQ.ofRat (a - b) * (CQ.conj (x b') * y b') else 0) +
          CQ.ofRat b * (CQ.conj (x b') * y c') := by
        intro c'
        unfold pottsK
        by_cases h : b' = c'
        · subst h; simp only [ite_true]; ext <;> simp <;> grind
        · have h' : c' ≠ b' := fun hcb => h hcb.symm
          simp only [h, h', ite_false]; ext <;> simp <;> grind
      rw [finSum_congr hterm, finSum_add, finSum_delta b', finSum_mul_left, finSum_mul_left]
    rw [finSum_congr hsplit, finSum_add, finSum_mul_left, finSum_mul_left,
        finSum_mul_right, ← finSum_conj]
  have hfluct : finSum q (fun c => CQ.conj (vecFluct x c) * vecFluct y c) =
      finSum q (fun c => CQ.conj (x c) * y c) -
      CQ.ofRat (1 / (q : Rat)) * (CQ.conj (finSum q x) * finSum q y) := by
    unfold vecFluct vecMean
    have hterm : ∀ c : Fin q,
        CQ.conj (x c - CQ.smulR (1 / (q : Rat)) (finSum q x)) *
          (y c - CQ.smulR (1 / (q : Rat)) (finSum q y)) =
        (CQ.conj (x c) * y c +
         CQ.ofRat (1 / ((q : Rat) * (q : Rat))) * (CQ.conj (finSum q x) * finSum q y)) +
        (-(CQ.conj (x c) * CQ.smulR (1 / (q : Rat)) (finSum q y)) +
         -(CQ.conj (CQ.smulR (1 / (q : Rat)) (finSum q x)) * y c)) := by
      intro c; ext <;> simp <;> grind
    rw [finSum_congr hterm, finSum_add, finSum_add, finSum_add]
    have hc2 : finSum q (fun _ => CQ.ofRat (1 / ((q : Rat) * (q : Rat))) * (CQ.conj (finSum q x) * finSum q y)) =
               CQ.ofRat (1 / (q : Rat)) * (CQ.conj (finSum q x) * finSum q y) := by
      rw [finSum_const]
      ext <;> simp <;> grind
    have hc3 : finSum q (fun c => -(CQ.conj (x c) * CQ.smulR (1 / (q : Rat)) (finSum q y))) =
               -(CQ.ofRat (1 / (q : Rat)) * (CQ.conj (finSum q x) * finSum q y)) := by
      have hneg : ∀ c, -(CQ.conj (x c) * CQ.smulR (1 / (q : Rat)) (finSum q y)) =
                       CQ.conj (x c) * (-(CQ.smulR (1 / (q : Rat)) (finSum q y))) := by
        intro c; ext <;> simp <;> grind
      rw [finSum_congr hneg, finSum_mul_right, ← finSum_conj]
      ext <;> simp <;> grind
    have hc4 : finSum q (fun c => -(CQ.conj (CQ.smulR (1 / (q : Rat)) (finSum q x)) * y c)) =
               -(CQ.ofRat (1 / (q : Rat)) * (CQ.conj (finSum q x) * finSum q y)) := by
      have hneg : ∀ c, -(CQ.conj (CQ.smulR (1 / (q : Rat)) (finSum q x)) * y c) =
                       (-(CQ.conj (CQ.smulR (1 / (q : Rat)) (finSum q x)))) * y c := by
        intro c; ext <;> simp <;> grind
      rw [finSum_congr hneg, finSum_mul_left]
      ext <;> simp <;> grind
    rw [hc2, hc3, hc4]
    ext <;> simp <;> grind
  rw [hnorm_eq, hkxy, hfluct]
  -- Abstract algebraic reduction in 2 complex sums `D` and `P`
  have hS_eq : pottsRowSum q a b = a - b + (q : Rat) * b := by
    unfold pottsRowSum
    have hq' : (q : Rat) = ((q - 1 : Nat) : Rat) + 1 := by
      have : q = (q - 1) + 1 := by omega
      have hcast : (q : Rat) = (((q - 1) + 1 : Nat) : Rat) := by rw [← this]
      grind
    grind
  have hmean_prod : CQ.conj (vecMean x) * vecMean y =
      CQ.ofRat (1 / ((q : Rat) * (q : Rat))) * (CQ.conj (finSum q x) * finSum q y) := by
    unfold vecMean; ext <;> simp <;> grind
  rw [hmean_prod]
  let D : CQ := finSum q (fun c => CQ.conj (x c) * y c)
  let P : CQ := CQ.conj (finSum q x) * finSum q y
  have hdiv2 : ∀ (x y z : Rat), y ≠ 0 → z ≠ 0 → (x / y) / z = x / (z * y) := by
    intro x y z hy hz
    have hzy : z * y ≠ 0 := by
      intro h; have : (z * y) * (1 / y) = 0 := by rw [h]; grind
      exact hz (by grind)
    grind
  have hcoef_D : pottsRatio q a b / (q : Rat) = (a - b) / ((q : Rat) * pottsRowSum q a b) := by
    unfold pottsRatio
    exact hdiv2 (a - b) (pottsRowSum q a b) (q : Rat) hSne hqne
  change CQ.smulR (1 / ((q : Rat) * pottsRowSum q a b)) (CQ.ofRat (a - b) * D + CQ.ofRat b * P) =
         CQ.ofRat (1 / ((q : Rat) * (q : Rat))) * P +
         CQ.ofRat (pottsRatio q a b / (q : Rat)) * (D - CQ.ofRat (1 / (q : Rat)) * P)
  rw [hcoef_D]
  exact rat_potts_iso_cq a b (q : Rat) (pottsRowSum q a b) D P hqne hSne hS_eq

/-- **Theorem 17 (Exact Unweighted Euclidean Unitary Isometry for `q = 2` whenever `r_2 = ρ²`).**
    Mapping `u ↦ (ū, ρ · (u_0 - u_1)/2)` is an EXACT isometry onto standard Euclidean `Q[i]²`. -/
theorem gnsQuot_unitary_q2 {k : Nat} {a b ρ : Rat}
    (hab : b < a) (hS : 0 < pottsRowSum 2 a b) (hrho : pottsRatio 2 a b = ρ * ρ)
    (u v : (pottsHermitianPSD (by omega : 1 ≤ 2) k (by grind) hS).GNSQuot) :
    let xu := gnsQuotToPhys (by omega : 1 ≤ 2) k hab hS u
    let xv := gnsQuotToPhys (by omega : 1 ≤ 2) k hab hS v
    let Ψ : (Fin 2 → CQ) → CQ × CQ := fun w =>
      (CQ.smulR (1 / 2) (w 0 + w 1), CQ.smulR (ρ / 2) (w 0 - w 1))
    (pottsHermitianPSD (by omega : 1 ≤ 2) k (by grind) hS).gnsInner u v =
    CQ.conj (Ψ xu).1 * (Ψ xv).1 + CQ.conj (Ψ xu).2 * (Ψ xv).2 := by
  dsimp only
  rw [gnsQuot_isometry_orthogonal (by omega : 1 ≤ 2) k hab hS u v, hrho]
  let xu := gnsQuotToPhys (by omega : 1 ≤ 2) k hab hS u
  let xv := gnsQuotToPhys (by omega : 1 ≤ 2) k hab hS v
  have hfin2 : ∀ f : Fin 2 → CQ, finSum 2 f = f 0 + f 1 := by
    intro f
    simp only [finSum, CQ.zero_add]
    rfl
  have hmean_u : vecMean xu = CQ.smulR (1 / 2) (xu 0 + xu 1) := by
    unfold vecMean; rw [hfin2]; rfl
  have hmean_v : vecMean xv = CQ.smulR (1 / 2) (xv 0 + xv 1) := by
    unfold vecMean; rw [hfin2]; rfl
  have hfluct_sum :
      finSum 2 (fun c => CQ.conj (vecFluct xu c) * vecFluct xv c) =
      CQ.conj (CQ.smulR (1 / 2) (xu 0 - xu 1)) * CQ.smulR (1 / 2) (xv 0 - xv 1) +
      CQ.conj (CQ.smulR (-(1 / 2)) (xu 0 - xu 1)) * CQ.smulR (-(1 / 2)) (xv 0 - xv 1) := by
    rw [hfin2]
    unfold vecFluct
    rw [hmean_u, hmean_v]
    have h0u : xu 0 - CQ.smulR (1 / 2) (xu 0 + xu 1) = CQ.smulR (1 / 2) (xu 0 - xu 1) := by
      ext <;> simp <;> grind
    have h1u : xu 1 - CQ.smulR (1 / 2) (xu 0 + xu 1) = CQ.smulR (-(1 / 2)) (xu 0 - xu 1) := by
      ext <;> simp <;> grind
    have h0v : xv 0 - CQ.smulR (1 / 2) (xv 0 + xv 1) = CQ.smulR (1 / 2) (xv 0 - xv 1) := by
      ext <;> simp <;> grind
    have h1v : xv 1 - CQ.smulR (1 / 2) (xv 0 + xv 1) = CQ.smulR (-(1 / 2)) (xv 0 - xv 1) := by
      ext <;> simp <;> grind
    rw [h0u, h1u, h0v, h1v]
  change CQ.conj (vecMean xu) * vecMean xv +
         CQ.ofRat ((ρ * ρ) / (2 : Rat)) * finSum 2 (fun c => CQ.conj (vecFluct xu c) * vecFluct xv c) = _
  rw [hmean_u, hmean_v, hfluct_sum]
  let du : CQ := xu 0 - xu 1
  let dv : CQ := xv 0 - xv 1
  change CQ.conj (CQ.smulR (1 / 2) (xu 0 + xu 1)) * CQ.smulR (1 / 2) (xv 0 + xv 1) +
         CQ.ofRat ((ρ * ρ) / (2 : Rat)) *
           (CQ.conj (CQ.smulR (1 / 2) du) * CQ.smulR (1 / 2) dv +
            CQ.conj (CQ.smulR (-(1 / 2)) du) * CQ.smulR (-(1 / 2)) dv) =
         CQ.conj (CQ.smulR (1 / 2) (xu 0 + xu 1)) * CQ.smulR (1 / 2) (xv 0 + xv 1) +
         CQ.conj (CQ.smulR (ρ / 2) du) * CQ.smulR (ρ / 2) dv
  congr 1
  ext <;> simp <;> grind

/-- Normalized Potts transfer matrix `T = (1 / S) K_{a,b}^{(q)}`. -/
def pottsTransfer {q : Nat} (a b : Rat) (v : Fin q → CQ) (c : Fin q) : CQ :=
  CQ.smulR (1 / pottsRowSum q a b) (finSum q (fun d => CQ.ofRat (pottsK q a b c d) * v d))

/-- **Theorem 18 (Exact Eigenaction & Contraction of the Normalized Transfer Operator `T`).**
    `T` preserves `vecMean` with eigenvalue `1` and contracts `vecFluct` by exact factor `r_q`. -/
theorem potts_transfer_eigenaction_and_contraction {q : Nat} (hq : 1 ≤ q) {a b : Rat}
    (hab : b ≤ a) (hb : 0 ≤ b) (hS : 0 < pottsRowSum q a b) (v : Fin q → CQ) :
    vecMean (pottsTransfer a b v) = vecMean v ∧
    (∀ c, vecFluct (pottsTransfer a b v) c = CQ.smulR (pottsRatio q a b) (vecFluct v c)) ∧
    (kernelForm (pottsK q a b) (pottsTransfer a b v) (pottsTransfer a b v)).re ≤
    (kernelForm (pottsK q a b) v v).re := by
  have hSne : pottsRowSum q a b ≠ 0 := by grind
  have hqne : (q : Rat) ≠ 0 := by have := rat_nat_pos (by omega : 0 < q); grind
  have hTval : ∀ c : Fin q,
      pottsTransfer a b v c =
      CQ.smulR (pottsRatio q a b) (v c) + CQ.smulR (b / pottsRowSum q a b) (finSum q v) := by
    intro c
    unfold pottsTransfer pottsRatio
    have hterm : ∀ d : Fin q,
        CQ.ofRat (pottsK q a b c d) * v d =
        (if d = c then CQ.ofRat (a - b) * v c else 0) + CQ.ofRat b * v d := by
      intro d; unfold pottsK
      by_cases h : c = d
      · subst h; simp only [ite_true]; ext <;> simp <;> grind
      · have h' : d ≠ c := fun hdc => h hdc.symm
        simp only [h, h', ite_false]; ext <;> simp <;> grind
    rw [finSum_congr hterm, finSum_add, finSum_delta c, finSum_mul_left]
    ext <;> simp <;> grind
  have hsumT : finSum q (pottsTransfer a b v) = finSum q v := by
    rw [finSum_congr hTval, finSum_add]
    have h1 : finSum q (fun c => CQ.smulR (pottsRatio q a b) (v c)) =
              CQ.smulR (pottsRatio q a b) (finSum q v) := by
      rw [finSum_congr (fun c => (CQ.ofRat_mul _ _).symm), finSum_mul_left, CQ.ofRat_mul]
    have h2 : finSum q (fun _ => CQ.smulR (b / pottsRowSum q a b) (finSum q v)) =
              CQ.ofRat (q : Rat) * CQ.smulR (b / pottsRowSum q a b) (finSum q v) :=
      finSum_const q _
    rw [h1, h2]
    have hS_eq : pottsRowSum q a b = a - b + (q : Rat) * b := by
      unfold pottsRowSum
      have hq' : (q : Rat) = ((q - 1 : Nat) : Rat) + 1 := by
        have : q = (q - 1) + 1 := by omega
        have hcast : (q : Rat) = (((q - 1) + 1 : Nat) : Rat) := by rw [← this]
        grind
      grind
    have halg : ∀ (s : Rat) (z : CQ), s = a - b + (q : Rat) * b → s ≠ 0 →
        CQ.smulR ((a - b) / s) z + CQ.ofRat (q : Rat) * CQ.smulR (b / s) z = z := by
      intro s z hs hsn; ext <;> simp <;> grind
    exact halg (pottsRowSum q a b) (finSum q v) hS_eq hSne
  have hmean : vecMean (pottsTransfer a b v) = vecMean v := by
    unfold vecMean; rw [hsumT]
  have hfluct : ∀ c, vecFluct (pottsTransfer a b v) c = CQ.smulR (pottsRatio q a b) (vecFluct v c) := by
    intro c
    unfold vecFluct
    rw [hmean, hTval c]
    unfold vecMean pottsRatio
    have hS_eq : pottsRowSum q a b = a - b + (q : Rat) * b := by
      unfold pottsRowSum
      have hq' : (q : Rat) = ((q - 1 : Nat) : Rat) + 1 := by
        have : q = (q - 1) + 1 := by omega
        have hcast : (q : Rat) = (((q - 1) + 1 : Nat) : Rat) := by rw [← this]
        grind
      grind
    have halg : ∀ (s : Rat) (vc sv : CQ), s = a - b + (q : Rat) * b → s ≠ 0 →
        CQ.smulR ((a - b) / s) vc + CQ.smulR (b / s) sv - CQ.smulR (1 / (q : Rat)) sv =
        CQ.smulR ((a - b) / s) (vc - CQ.smulR (1 / (q : Rat)) sv) := by
      intro s vc sv hs hsn; ext <;> simp <;> grind
    exact halg (pottsRowSum q a b) (v c) (finSum q v) hS_eq hSne
  refine ⟨hmean, hfluct, ?_⟩
  have hd1 := potts_orthogonal_decomp hq a b (pottsTransfer a b v)
  have hd2 := potts_orthogonal_decomp hq a b v
  rw [hsumT] at hd1
  have hdiffs : finSumR q (fun c => finSumR q (fun d => CQ.normSq (pottsTransfer a b v c - pottsTransfer a b v d))) =
      (pottsRatio q a b * pottsRatio q a b) *
      finSumR q (fun c => finSumR q (fun d => CQ.normSq (v c - v d))) := by
    have hcd : ∀ c d : Fin q,
        CQ.normSq (pottsTransfer a b v c - pottsTransfer a b v d) =
        (pottsRatio q a b * pottsRatio q a b) * CQ.normSq (v c - v d) := by
      intro c d
      have hsub : pottsTransfer a b v c - pottsTransfer a b v d =
                  vecFluct (pottsTransfer a b v) c - vecFluct (pottsTransfer a b v) d := by
        unfold vecFluct; ext <;> simp <;> grind
      have hsubv : v c - v d = vecFluct v c - vecFluct v d := by
        unfold vecFluct; ext <;> simp <;> grind
      rw [hsub, hfluct c, hfluct d, hsubv]
      unfold CQ.normSq; simp; grind
    rw [finSumR_congr (fun c => by rw [finSumR_congr (hcd c), finSumR_mul_left]), finSumR_mul_left]
  rw [hdiffs] at hd1
  have hr_nn : 0 ≤ pottsRatio q a b := rat_div_nonneg (by grind) hS
  have hr_le1 : pottsRatio q a b ≤ 1 := by
    have hqb : 0 ≤ ((q - 1 : Nat) : Rat) * b := Rat.mul_nonneg (by grind) hb
    have hdiff : 0 ≤ pottsRowSum q a b - (a - b) := by unfold pottsRowSum; grind
    have hsub := rat_div_nonneg hdiff hS
    have h1 : (pottsRowSum q a b - (a - b)) / pottsRowSum q a b = 1 - pottsRatio q a b := by
      unfold pottsRatio; grind
    grind
  have hr2_le1 : pottsRatio q a b * pottsRatio q a b ≤ 1 := by
    have h1 := Rat.mul_nonneg hr_nn (by grind : 0 ≤ 1 - pottsRatio q a b)
    grind
  have hsum_nn : 0 ≤ finSumR q (fun c => finSumR q (fun d => CQ.normSq (v c - v d))) :=
    finSumR_nonneg q _ (fun c => finSumR_nonneg q _ (fun d => CQ.normSq_nonneg _))
  have hterm_le : ((a - b) / 2) * ((pottsRatio q a b * pottsRatio q a b) *
      finSumR q (fun c => finSumR q (fun d => CQ.normSq (v c - v d)))) ≤
      ((a - b) / 2) * finSumR q (fun c => finSumR q (fun d => CQ.normSq (v c - v d))) := by
    have hcoef_nn : 0 ≤ (a - b) / 2 := rat_div_nonneg (by grind) (by decide)
    have hmul := Rat.mul_nonneg hcoef_nn (Rat.mul_nonneg (by grind : 0 ≤ 1 - pottsRatio q a b * pottsRatio q a b) hsum_nn)
    grind
  have hqpos : (0 : Rat) < (q : Rat) := rat_nat_pos (by omega)
  have hqle : (q : Rat) * (kernelForm (pottsK q a b) (pottsTransfer a b v) (pottsTransfer a b v)).re ≤
              (q : Rat) * (kernelForm (pottsK q a b) v v).re := by grind
  have hdiv := rat_div_nonneg (by grind : 0 ≤ (q : Rat) * ((kernelForm (pottsK q a b) v v).re -
      (kernelForm (pottsK q a b) (pottsTransfer a b v) (pottsTransfer a b v)).re)) hqpos
  have hcancel : ((q : Rat) * ((kernelForm (pottsK q a b) v v).re -
      (kernelForm (pottsK q a b) (pottsTransfer a b v) (pottsTransfer a b v)).re)) / (q : Rat) =
      (kernelForm (pottsK q a b) v v).re -
      (kernelForm (pottsK q a b) (pottsTransfer a b v) (pottsTransfer a b v)).re := by
    grind
  grind

/-! ## Section 7: Perron-Consistency Dichotomy (External Field `h ≠ 0`) and 1+1D Axial-Gauge Equivalence -/

/-- Exact positive-definite symmetric external-field kernel `K_field = [[5, 2], [2, 2]]`
    with `det = 6 > 0`, `tr = 7 > 0`, eigenvalues `{6, 1}`, and Perron eigenvector `ψ = (2, 1)`. -/
def fieldK (i j : Fin 2) : Rat :=
  if i.val = 0 then (if j.val = 0 then 5 else 2)
  else (if j.val = 0 then 2 else 2)

def fieldPsi (i : Fin 2) : Rat := if i.val = 0 then 2 else 1

/-- Open-boundary null witness at depth `m = 2` for `K_field`: `A(0,0)=2, A(0,1)=-5, A(1,·)=0`. -/
def fieldOpenWitness : Obs 2 1 :=
  fun (x₀, (x₁, ())) =>
    if x₀.val = 0 then (if x₁.val = 0 then CQ.ofRat 2 else CQ.ofRat (-5)) else 0

/-- **Theorem 19 (Open-Boundary Depth-Inclusion Failure under External Field `h ≠ 0`).**
    For `K_field = [[5, 2], [2, 2]]`: `det = 6 > 0`, `Φ_2(A) = 0`, YET `(Φ_3(ι A))(0) = 30 ≠ 0`.
    Thus naive open-boundary depth inclusion BREAKS `ker Φ` when `1` is not a Perron eigenvector! -/
private theorem finSum_two (f : Fin 2 → CQ) : finSum 2 f = f 0 + f 1 := by
  simp only [finSum, CQ.zero_add]; rfl

private theorem finSumR_two (f : Fin 2 → Rat) : finSumR 2 f = f 0 + f 1 := by
  simp only [finSumR]; change 0 + f 0 + f 1 = f 0 + f 1; grind

theorem open_depthEmbed_breaks_ker_witness :
    (fieldK 0 0 * fieldK 1 1 - fieldK 0 1 * fieldK 1 0 = 6) ∧
    (∀ c : Fin 2, phiMap fieldK 1 fieldOpenWitness c = 0) ∧
    (phiMap fieldK 2 (depthEmbed fieldOpenWitness) 0 = CQ.ofRat 30) ∧
    (phiMap fieldK 2 (depthEmbed fieldOpenWitness) 0 ≠ 0) := by
  have hdet : fieldK 0 0 * fieldK 1 1 - fieldK 0 1 * fieldK 1 0 = 6 := by
    simp [fieldK]; grind
  have hphi2 : ∀ c : Fin 2, phiMap fieldK 1 fieldOpenWitness c = 0 := by
    intro c
    match c with
    | ⟨0, _⟩ =>
      change finSum 2 (fun x₁ => CQ.ofRat (fieldK 0 x₁ * 1) * fieldOpenWitness (0, (x₁, ()))) = 0
      rw [finSum_two]
      simp [fieldK, fieldOpenWitness]; ext <;> simp <;> grind
    | ⟨1, _⟩ =>
      change finSum 2 (fun x₁ => CQ.ofRat (fieldK 1 x₁ * 1) * fieldOpenWitness (1, (x₁, ()))) = 0
      rw [finSum_two]
      simp [fieldK, fieldOpenWitness]; ext <;> simp <;> grind
  have hphi3 : phiMap fieldK 2 (depthEmbed fieldOpenWitness) 0 = CQ.ofRat 30 := by
    change finSum 2 (fun x₁ => finSum 2 (fun x₂ =>
      CQ.ofRat (fieldK 0 x₁ * (fieldK x₁ x₂ * 1)) * fieldOpenWitness (0, (x₁, ())))) = CQ.ofRat 30
    rw [finSum_two, finSum_two, finSum_two]
    simp [fieldK, fieldOpenWitness]; ext <;> simp <;> grind
  refine ⟨hdet, hphi2, hphi3, ?_⟩
  rw [hphi3]
  intro h0
  have hre := congrArg CQ.re h0
  simp at hre

/-- Perron-weighted null witness at depth `m = 2` for `K_field`, `ψ = (2, 1)`:
    `A_ψ(0,0) = 1, A_ψ(0,1) = -5, A_ψ(1,·) = 0`. -/
def fieldPerronWitness : Obs 2 1 :=
  fun (x₀, (x₁, ())) =>
    if x₀.val = 0 then (if x₁.val = 0 then CQ.ofRat 1 else CQ.ofRat (-5)) else 0

/-- **Theorem 20 (Exact Perron Restoration for `K_field = [[5, 2], [2, 2]]`, `ψ = (2, 1)`, `λ = 6`).**
    `K_field ψ = 6 ψ`, `Φ_2^(ψ)(A_ψ) = 0`, AND `Φ_3^(ψ)(ι A_ψ) = 0`! -/
theorem perron_witness_5_2_2 :
    (∀ i : Fin 2, finSumR 2 (fun j => fieldK i j * fieldPsi j) = 6 * fieldPsi i) ∧
    (∀ c : Fin 2, phiMapPsi fieldK fieldPsi 1 fieldPerronWitness c = 0) ∧
    (∀ c : Fin 2, phiMapPsi fieldK fieldPsi 2 (depthEmbed fieldPerronWitness) c = 0) := by
  have heig : ∀ i : Fin 2, finSumR 2 (fun j => fieldK i j * fieldPsi j) = 6 * fieldPsi i := by
    intro i
    rw [finSumR_two]
    match i with
    | ⟨0, _⟩ => simp [fieldK, fieldPsi]; grind
    | ⟨1, _⟩ => simp [fieldK, fieldPsi]; grind
  have hphi2 : ∀ c : Fin 2, phiMapPsi fieldK fieldPsi 1 fieldPerronWitness c = 0 := by
    intro c
    match c with
    | ⟨0, _⟩ =>
      change finSum 2 (fun x₁ => CQ.ofRat (fieldK 0 x₁ * fieldPsi x₁) * fieldPerronWitness (0, (x₁, ()))) = 0
      rw [finSum_two]
      simp [fieldK, fieldPsi, fieldPerronWitness]; ext <;> simp <;> grind
    | ⟨1, _⟩ =>
      change finSum 2 (fun x₁ => CQ.ofRat (fieldK 1 x₁ * fieldPsi x₁) * fieldPerronWitness (1, (x₁, ()))) = 0
      rw [finSum_two]
      simp [fieldK, fieldPsi, fieldPerronWitness]; ext <;> simp <;> grind
  refine ⟨heig, hphi2, fun c => perron_depthEmbed_preserves_ker fieldK fieldPsi 6 heig 1 fieldPerronWitness hphi2 c⟩

/-- **Theorem 21 (1+1D `Z_2` Plaquette-Strip Axial-Gauge Bijection to the 1D Spin Chain).**
    With horizontal temporal rail links `u_top(t) = u_bot(t) = +1` (axial gauge), leaving
    vertical spatial rungs `σ(t) = u_rung(t) ∈ {±1}` unconstrained, every plaquette product
    `u_top(t) * u_rung(t+1) * u_bot(t) * u_rung(t)` reduces identically to `σ(t) * σ(t+1)`,
    and the Wilson plaquette weight equals the 1D Ising bond weight `pottsK 2 a b`. -/
def z2Spin (i : Fin 2) : Int := if i.val = 0 then 1 else -1

def plaquetteVal (uTop uRight uBot uLeft : Int) : Int := uTop * uRight * uBot * uLeft

theorem axial_gauge_plaquette_eq_spin_bond (a b : Rat) (s₁ s₂ : Fin 2) :
    let p := plaquetteVal 1 (z2Spin s₂) 1 (z2Spin s₁)
    (if p = 1 then a else b) = pottsK 2 a b s₁ s₂ := by
  match s₁, s₂ with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [plaquetteVal, z2Spin, pottsK]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [plaquetteVal, z2Spin, pottsK]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [plaquetteVal, z2Spin, pottsK]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [plaquetteVal, z2Spin, pottsK]

end GNSQuotient
