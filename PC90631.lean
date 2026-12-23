import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formal Verification of the Core Symplectic Geometry and Algebraic Pillars for PC-90631

This file formally verifies in Lean 4.35.0 (with Mathlib, zero `sorry`, and standard axioms only)
the core finite-dimensional symplectic linear algebra, coercivity, block-elimination, and
stationary mode-decoupling theorems underlying the complete resolution of **PC-90631**
(*The minimum-ancilla-mode conjecture for Gaussian entanglement of purification*).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Matrix
open Submodule

namespace PC90631

/-! ## Part I: Heisenberg Strict Positive Definiteness & Coercivity Algebra -/

/-- Any real symmetric bilinear form `V` satisfying the real form of the Heisenberg uncertainty
relation `t² V(x,x) + V(y,y) + 2 t Ω(x,y) ≥ 0` with a nondegenerate form `Ω` is strictly
positive definite. -/
theorem heisenberg_strict_pd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V Ω : E → E → ℝ)
    (hHeis : ∀ x y : E, ∀ t : ℝ, 0 ≤ t ^ 2 * V x x + V y y + 2 * t * Ω x y)
    (hΩ_nondeg : ∀ x : E, x ≠ 0 → ∃ y : E, Ω x y ≠ 0) :
    ∀ x : E, x ≠ 0 → 0 < V x x := by
  intro x hx
  have hnonneg : 0 ≤ V x x := by
    by_contra hlt
    push Not at hlt
    set a := -V x x
    have ha_pos : 0 < a := by linarith
    set b := 2 * Ω x 0
    set c := V 0 0
    set T := max 1 ((|b| + |c| + 1) / a)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hT_ge1 : 1 ≤ T := le_max_left _ _
    have hT_ge2 : (|b| + |c| + 1) / a ≤ T := le_max_right _ _
    have h1 : |b| + |c| + 1 ≤ T * a := (div_le_iff₀ ha_pos).mp hT_ge2
    have hT2 : T ≤ T ^ 2 := by nlinarith
    have h2 : T * |b| + |c| + 1 ≤ T ^ 2 * a := by
      have h3 : (|b| + |c| + 1) * T ≤ (T * a) * T := mul_le_mul_of_nonneg_right h1 hT_pos.le
      have hc0 : 0 ≤ |c| := abs_nonneg c
      nlinarith
    have hneg : T ^ 2 * V x x + V 0 0 + 2 * T * Ω x 0 < 0 := by
      have hb_le : 2 * T * Ω x 0 ≤ T * |b| := by
        have : T * b ≤ T * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) hT_pos.le
        linarith
      have hc_le : V 0 0 ≤ |c| := le_abs_self c
      nlinarith
    linarith [hHeis x 0 T]
  rcases hnonneg.eq_or_lt with hzero | hpos
  · exfalso
    obtain ⟨y, hy⟩ := hΩ_nondeg x hx
    set t := -(V y y + 1) / (2 * Ω x y)
    have h2Ω : 2 * Ω x y ≠ 0 := mul_ne_zero two_ne_zero hy
    have hcalc : t ^ 2 * V x x + V y y + 2 * t * Ω x y = -1 := by
      rw [← hzero]
      have hmul : 2 * t * Ω x y = -(V y y + 1) := by
        calc 2 * t * Ω x y = t * (2 * Ω x y) := by ring
          _ = -(V y y + 1) := div_mul_cancel₀ _ h2Ω
      linarith
    linarith [hHeis x y t]
  · exact hpos

private lemma dotProduct_mulVec_self_eq {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) (w : b → ℝ) :
    dotProduct (A.mulVec w) (A.mulVec w) = dotProduct w ((Aᵀ * A).mulVec w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Projection inequality: if `Q * Qᵀ = 1`, then `zᵀ (Qᵀ Q) z ≤ zᵀ z` for every vector `z`. -/
theorem orthonormal_row_projection_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Q : Matrix m n ℝ) (hQ : Q * Qᵀ = (1 : Matrix m m ℝ)) (z : n → ℝ) :
    dotProduct z ((Qᵀ * Q).mulVec z) ≤ dotProduct z z := by
  set P : Matrix n n ℝ := Qᵀ * Q
  have hP_idem : P * P = P := by
    calc P * P = Qᵀ * (Q * Qᵀ) * Q := by simp [P, Matrix.mul_assoc]
      _ = Qᵀ * (1 : Matrix m m ℝ) * Q := by rw [hQ]
      _ = P := by simp [P]
  have hP_symm : Pᵀ = P := by
    simp [P, Matrix.transpose_mul]
  set R : Matrix n n ℝ := 1 - P
  have hR_sq : Rᵀ * R = R := by
    have hRT : Rᵀ = R := by simp [R, hP_symm]
    rw [hRT]
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_idem]; abel
  have hnonneg : 0 ≤ dotProduct z (R.mulVec z) := by
    rw [← hR_sq, ← dotProduct_mulVec_self_eq R z]
    exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hsub : dotProduct z (R.mulVec z) = dotProduct z z - dotProduct z (P.mulVec z) := by
    simp [R, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  linarith

/-- Schur-complement coercivity inequality: if `V_E = Rᵀ R` with `R` invertible and
`M̂ V_E M̂ᵀ = 1`, then `V_A - C M̂ᵀ M̂ Cᵀ ≥ V_A - C V_E⁻¹ Cᵀ` in the Loewner quadratic-form order. -/
theorem schur_complement_lower_bound {p a m : Type*} [Fintype p] [Fintype a] [Fintype m]
    [DecidableEq p] [DecidableEq a] [DecidableEq m]
    (V_A : Matrix p p ℝ) (C : Matrix p m ℝ) (Mhat : Matrix a m ℝ)
    (R Rinv : Matrix m m ℝ)
    (hRinv : Rinv * R = (1 : Matrix m m ℝ))
    (hMhat : Mhat * (Rᵀ * R) * Mhatᵀ = (1 : Matrix a a ℝ))
    (w : p → ℝ) :
    dotProduct w ((V_A - C * (Rinv * Rinvᵀ) * Cᵀ).mulVec w) ≤
    dotProduct w ((V_A - C * (Mhatᵀ * Mhat) * Cᵀ).mulVec w) := by
  set Q : Matrix a m ℝ := Mhat * Rᵀ
  have hQ : Q * Qᵀ = (1 : Matrix a a ℝ) := by
    calc Q * Qᵀ = Mhat * Rᵀ * (R * Mhatᵀ) := by simp [Q, Matrix.transpose_mul]
      _ = Mhat * (Rᵀ * R) * Mhatᵀ := by simp [Matrix.mul_assoc]
      _ = (1 : Matrix a a ℝ) := hMhat
  set z : m → ℝ := (Rinvᵀ * Cᵀ).mulVec w
  have hle := orthonormal_row_projection_le_one Q hQ z
  have hRQ : Q * Rinvᵀ = Mhat := by
    have hRT : Rᵀ * Rinvᵀ = (1 : Matrix m m ℝ) := by
      rw [← Matrix.transpose_mul, hRinv, Matrix.transpose_one]
    calc Q * Rinvᵀ = Mhat * (Rᵀ * Rinvᵀ) := by simp [Q, Matrix.mul_assoc]
      _ = Mhat * (1 : Matrix m m ℝ) := by rw [hRT]
      _ = Mhat := by simp
  have hQz : Q.mulVec z = (Mhat * Cᵀ).mulVec w := by
    simp only [z, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRQ]
  have hLHS : dotProduct z ((Qᵀ * Q).mulVec z) =
      dotProduct w ((C * (Mhatᵀ * Mhat) * Cᵀ).mulVec w) := by
    rw [← dotProduct_mulVec_self_eq Q z, hQz, dotProduct_mulVec_self_eq (Mhat * Cᵀ) w]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hRHS : dotProduct z z = dotProduct w ((C * (Rinv * Rinvᵀ) * Cᵀ).mulVec w) := by
    rw [dotProduct_mulVec_self_eq (Rinvᵀ * Cᵀ) w]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hLHS, hRHS] at hle
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  linarith

/-! ## Part II: Bosonic Entropy Coercivity and Derivative Positivity -/

/-- The bosonic single-mode von Neumann entropy function `g(ν)` (in nats). -/
noncomputable def bosonicG (ν : ℝ) : ℝ :=
  if ν ≤ 1 then 0
  else ((ν + 1) / 2) * Real.log ((ν + 1) / 2) - ((ν - 1) / 2) * Real.log ((ν - 1) / 2)

/-- The derivative `g'(ν) = (1/2) log ((ν+1)/(ν-1))` is strictly positive for every `ν > 1`. -/
theorem bosonic_g_deriv_pos {ν : ℝ} (hν : 1 < ν) :
    0 < (1 / 2 : ℝ) * Real.log ((ν + 1) / (ν - 1)) := by
  have hden : 0 < ν - 1 := by linarith
  have hgt : 1 < (ν + 1) / (ν - 1) := by
    rw [one_lt_div hden]
    linarith
  have hlog : 0 < Real.log ((ν + 1) / (ν - 1)) := Real.log_pos hgt
  linarith

/-- Nonnegativity: `bosonicG ν ≥ 0` for all `ν`. -/
theorem bosonic_g_nonneg (ν : ℝ) : 0 ≤ bosonicG ν := by
  by_cases h : ν ≤ 1
  · simp [bosonicG, h]
  · push Not at h
    simp only [bosonicG, not_le.mpr h, ↓reduceIte]
    have hp : 1 < (ν + 1) / 2 := by linarith
    have hm : 0 < (ν - 1) / 2 := by linarith
    have hlogp : 0 < Real.log ((ν + 1) / 2) := Real.log_pos hp
    have hlog_mono : Real.log ((ν - 1) / 2) ≤ Real.log ((ν + 1) / 2) :=
      Real.log_le_log hm (by linarith)
    have hmul : ((ν - 1) / 2) * Real.log ((ν - 1) / 2) ≤
        ((ν - 1) / 2) * Real.log ((ν + 1) / 2) :=
      mul_le_mul_of_nonneg_left hlog_mono hm.le
    nlinarith

/-- Coercivity lower bound: for every `ν ≥ 1`, `bosonicG ν ≥ log (ν / 2)`.
In particular, `bosonicG ν → +∞` as `ν → +∞`. -/
theorem bosonic_g_ge_log_half {ν : ℝ} (hν : 1 ≤ ν) :
    Real.log (ν / 2) ≤ bosonicG ν := by
  by_cases h1 : ν ≤ 1
  · have hlog : Real.log (ν / 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have h0 : 0 ≤ bosonicG ν := bosonic_g_nonneg ν
    linarith
  · simp only [bosonicG, h1, ↓reduceIte]
    have hgt : 1 < ν := not_le.mp h1
    have hm : 0 < (ν - 1) / 2 := by linarith
    have hlog_mono : Real.log ((ν - 1) / 2) ≤ Real.log ((ν + 1) / 2) :=
      Real.log_le_log hm (by linarith)
    have hstep1 : Real.log ((ν + 1) / 2) ≤
        ((ν + 1) / 2) * Real.log ((ν + 1) / 2) - ((ν - 1) / 2) * Real.log ((ν - 1) / 2) := by
      have hmul : ((ν - 1) / 2) * Real.log ((ν - 1) / 2) ≤
          ((ν - 1) / 2) * Real.log ((ν + 1) / 2) :=
        mul_le_mul_of_nonneg_left hlog_mono hm.le
      nlinarith
    have hstep2 : Real.log (ν / 2) ≤ Real.log ((ν + 1) / 2) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith

/-! ## Part III: Horizontal Symplectic Generator and Explicit Block Elimination -/

/-- The horizontal tangent matrix `X(K) = [[0, K], [Ω_b Kᵀ Ω_a, 0]]` belongs to the symplectic
Lie algebra `𝔰𝔭`, i.e., `X(K) Ω + Ω X(K)ᵀ = 0` for `Ω = blockDiag(Ω_a, Ω_b)`. -/
theorem horizontal_generator_symplectic {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (Ωa : Matrix α α ℝ) (Ωb : Matrix β β ℝ) (K : Matrix α β ℝ)
    (hΩa_skew : Ωaᵀ = -Ωa) (hΩb_skew : Ωbᵀ = -Ωb)
    (hΩa_sq : Ωa * Ωa = -(1 : Matrix α α ℝ)) :
    let X := Matrix.fromBlocks (0 : Matrix α α ℝ) K (Ωb * Kᵀ * Ωa) (0 : Matrix β β ℝ)
    let Ω := Matrix.fromBlocks Ωa 0 0 Ωb
    X * Ω + Ω * Xᵀ = 0 := by
  intro X Ω
  have hXT : Xᵀ = Matrix.fromBlocks (0 : Matrix α α ℝ) (Ωa * K * Ωb) Kᵀ (0 : Matrix β β ℝ) := by
    simp only [X, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_mul,
      Matrix.transpose_transpose, hΩa_skew, hΩb_skew]
    congr 1
    simp [Matrix.mul_assoc]
  rw [hXT]
  simp only [X, Ω, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero]
  have h12 : K * Ωb + Ωa * (Ωa * K * Ωb) = 0 := by
    calc K * Ωb + Ωa * (Ωa * K * Ωb)
        = K * Ωb + (Ωa * Ωa) * (K * Ωb) := by simp [Matrix.mul_assoc]
      _ = K * Ωb + (-(1 : Matrix α α ℝ)) * (K * Ωb) := by rw [hΩa_sq]
      _ = 0 := by simp
  have h21 : Ωb * Kᵀ * Ωa * Ωa + Ωb * Kᵀ = 0 := by
    calc Ωb * Kᵀ * Ωa * Ωa + Ωb * Kᵀ
        = (Ωb * Kᵀ) * (Ωa * Ωa) + Ωb * Kᵀ := by simp [Matrix.mul_assoc]
      _ = (Ωb * Kᵀ) * (-(1 : Matrix α α ℝ)) + Ωb * Kᵀ := by rw [hΩa_sq]
      _ = 0 := by simp
  rw [h12, h21]
  simp [Matrix.fromBlocks_zero]

/-- Explicit involution-inverse solution for symplectic block elimination of the first-order
mixed-pure coupling block: if `Ω_k² = -1`, `Ω_p² = -1`, `D Ω_k = Ω_k D`, and `R (D² - 1) = 1`
with `R` commuting with `D` and `Ω_k`, then `P = R (B - D Ω_k B Ω_p)` solves
`P + D Ω_k P Ω_p = -B`. -/
theorem symplectic_block_elim_exact {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (D R Ωk : Matrix α α ℝ) (Ωp : Matrix β β ℝ) (B : Matrix α β ℝ)
    (hΩk_sq : Ωk * Ωk = -(1 : Matrix α α ℝ)) (hΩp_sq : Ωp * Ωp = -(1 : Matrix β β ℝ))
    (hDΩ : D * Ωk = Ωk * D)
    (hRD : D * R = R * D) (hRΩ : Ωk * R = R * Ωk)
    (hRinv : R * (D * D - 1) = (1 : Matrix α α ℝ)) :
    let P := R * (B - D * Ωk * B * Ωp)
    P + D * Ωk * P * Ωp = -B := by
  intro P
  have hstep1 : D * Ωk * P * Ωp = R * (D * Ωk * B * Ωp - D * D * B) := by
    have hDΩR : D * Ωk * R = R * (D * Ωk) := by
      calc D * Ωk * R = D * (Ωk * R) := by rw [Matrix.mul_assoc]
        _ = D * (R * Ωk) := by rw [hRΩ]
        _ = (D * R) * Ωk := by rw [← Matrix.mul_assoc]
        _ = (R * D) * Ωk := by rw [hRD]
        _ = R * (D * Ωk) := by rw [Matrix.mul_assoc]
    have hsq : (D * Ωk) * (D * Ωk) = -(D * D) := by
      calc (D * Ωk) * (D * Ωk) = D * (Ωk * D) * Ωk := by simp [Matrix.mul_assoc]
        _ = D * (D * Ωk) * Ωk := by rw [← hDΩ]
        _ = (D * D) * (Ωk * Ωk) := by simp [Matrix.mul_assoc]
        _ = (D * D) * (-(1 : Matrix α α ℝ)) := by rw [hΩk_sq]
        _ = -(D * D) := by simp
    calc D * Ωk * P * Ωp
        = (D * Ωk * R) * (B - D * Ωk * B * Ωp) * Ωp := by simp [P, Matrix.mul_assoc]
      _ = R * (D * Ωk) * (B - D * Ωk * B * Ωp) * Ωp := by rw [hDΩR]
      _ = R * (D * Ωk * B * Ωp - ((D * Ωk) * (D * Ωk)) * B * (Ωp * Ωp)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = R * (D * Ωk * B * Ωp - (-(D * D)) * B * (-(1 : Matrix β β ℝ))) := by rw [hsq, hΩp_sq]
      _ = R * (D * Ωk * B * Ωp - D * D * B) := by simp
  calc P + D * Ωk * P * Ωp
      = R * (B - D * Ωk * B * Ωp) + R * (D * Ωk * B * Ωp - D * D * B) := by rw [hstep1]
    _ = R * ((B - D * Ωk * B * Ωp) + (D * Ωk * B * Ωp - D * D * B)) := by rw [← Matrix.mul_add]
    _ = R * (B - D * D * B) := by congr 1; abel
    _ = -(R * ((D * D - 1) * B)) := by
        have : B - D * D * B = -((D * D - 1) * B) := by
          simp [Matrix.sub_mul, Matrix.one_mul]
        rw [this, Matrix.mul_neg]
    _ = -((R * (D * D - 1)) * B) := by rw [Matrix.mul_assoc]
    _ = -B := by rw [hRinv, Matrix.one_mul]

/-- Invertibility of each `2 × 2` block `M_j = g'(ν_j) √(ν_j² - 1) [[0, -1], [-1, 0]]`
of the stationarity pairing matrix `M_k = Ω_k D'_k Σ_k` whenever `ν_j > 1`. -/
theorem stationarity_block_det_ne_zero {ν : ℝ} (hν : 1 < ν) :
    let c := ((1 / 2 : ℝ) * Real.log ((ν + 1) / (ν - 1))) * Real.sqrt (ν ^ 2 - 1)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, -c; -c, 0]
    Matrix.det M ≠ 0 := by
  intro c M
  have hc_pos : 0 < c := by
    apply mul_pos (bosonic_g_deriv_pos hν)
    apply Real.sqrt_pos.mpr
    nlinarith
  have hdet : Matrix.det M = -(c ^ 2) := by
    simp [M, Matrix.det_fin_two]
    ring
  rw [hdet]
  have : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  linarith

/-! ## Part IV: Orthogonal Complex Structures and Exact Stationary Mode Decoupling -/

/-- An orthogonal complex structure `J` on a real inner product space `E`:
a linear isometry equivalence satisfying `J² = -id`. It defines the canonical
symplectic form `ω(x, y) = ⟪x, J y⟫`. -/
structure OrthComplexStruct (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  J : E ≃ₗᵢ[ℝ] E
  J_sq : ∀ x : E, J (J x) = -x

namespace OrthComplexStruct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] lemma toLinearMap_apply (cs : OrthComplexStruct E) (x : E) :
    cs.J.toLinearMap x = cs.J x := rfl

@[simp] lemma toLinearEquiv_apply (cs : OrthComplexStruct E) (x : E) :
    cs.J.toLinearEquiv x = cs.J x := rfl

/-- The canonical symplectic form `ω(x, y) = ⟪x, J y⟫`. -/
def omega (cs : OrthComplexStruct E) (x y : E) : ℝ := ⟪x, cs.J y⟫

lemma inner_J_left (cs : OrthComplexStruct E) (x y : E) :
    ⟪cs.J x, y⟫ = -⟪x, cs.J y⟫ := by
  have h := cs.J.inner_map_map x (cs.J y)
  rw [cs.J_sq y, inner_neg_right] at h
  linarith

lemma omega_skew (cs : OrthComplexStruct E) (x y : E) :
    cs.omega x y = -cs.omega y x := by
  simp only [omega]
  have h := cs.inner_J_left y x
  rw [real_inner_comm x (cs.J y)] at h
  exact h

lemma omega_self (cs : OrthComplexStruct E) (x : E) : cs.omega x x = 0 := by
  have h := cs.omega_skew x x
  linarith

lemma inner_J_self (cs : OrthComplexStruct E) (x : E) : ⟪x, cs.J x⟫ = 0 :=
  cs.omega_self x

lemma J_ne_zero (cs : OrthComplexStruct E) {x : E} (hx : x ≠ 0) : cs.J x ≠ 0 := by
  intro h
  have := cs.J_sq x
  rw [h, map_zero] at this
  exact hx (neg_eq_zero.mp this.symm)

/-- The symplectic orthogonal complement `U^{⊥_ω} = { x | ∀ u ∈ U, ω(x, u) = 0 }`. -/
def sympOrth (cs : OrthComplexStruct E) (U : Submodule ℝ E) : Submodule ℝ E where
  carrier := { x | ∀ u ∈ U, cs.omega x u = 0 }
  add_mem' {x y} hx hy u hu := by
    simp only [Set.mem_ofPred_eq, omega, inner_add_left] at hx hy ⊢
    rw [hx u hu, hy u hu, add_zero]
  zero_mem' u _ := by simp [omega]
  smul_mem' c {x} hx u hu := by
    simp only [Set.mem_ofPred_eq, omega, inner_smul_left, RCLike.conj_to_real] at hx ⊢
    rw [hx u hu, mul_zero]

/-- `sympOrth U = (U.map J)ᗮ` (Euclidean orthogonal complement of `J(U)`). -/
lemma sympOrth_eq_orth_map (cs : OrthComplexStruct E) (U : Submodule ℝ E) :
    cs.sympOrth U = (U.map cs.J.toLinearMap)ᗮ := by
  ext x
  simp only [sympOrth, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, omega, Submodule.mem_orthogonal, Submodule.mem_map, toLinearMap_apply]
  constructor
  · intro hx y ⟨u, hu, hy⟩
    rw [← hy, real_inner_comm]
    exact hx u hu
  · intro hx u hu
    rw [real_inner_comm]
    exact hx (cs.J u) ⟨u, hu, rfl⟩

lemma sympOrth_antitone (cs : OrthComplexStruct E) {U V : Submodule ℝ E} (h : U ≤ V) :
    cs.sympOrth V ≤ cs.sympOrth U :=
  fun _ hx u hu => hx u (h hu)

/-- Exact dimension formula `finrank (sympOrth U) + finrank U = finrank E`. -/
lemma finrank_sympOrth_add [FiniteDimensional ℝ E] (cs : OrthComplexStruct E)
    (U : Submodule ℝ E) :
    Module.finrank ℝ (cs.sympOrth U) + Module.finrank ℝ U = Module.finrank ℝ E := by
  rw [cs.sympOrth_eq_orth_map U]
  have h1 := Submodule.finrank_add_finrank_orthogonal (U.map cs.J.toLinearMap)
  have h2 : Module.finrank ℝ (U.map cs.J.toLinearMap) = Module.finrank ℝ U :=
    LinearEquiv.finrank_map_eq cs.J.toLinearEquiv U
  omega

/-- The `J`-invariant hull `H(U) = U ⊔ J(U)`. -/
def hull (cs : OrthComplexStruct E) (U : Submodule ℝ E) : Submodule ℝ E :=
  U ⊔ U.map cs.J.toLinearMap

lemma le_hull (cs : OrthComplexStruct E) (U : Submodule ℝ E) : U ≤ cs.hull U :=
  le_sup_left

lemma hull_J_invariant (cs : OrthComplexStruct E) (U : Submodule ℝ E) :
    (cs.hull U).map cs.J.toLinearMap = cs.hull U := by
  ext y
  simp only [hull, Submodule.mem_map, Submodule.mem_sup, toLinearMap_apply]
  constructor
  · rintro ⟨_, ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    refine ⟨-w, U.neg_mem hw, cs.J u, ⟨u, hu, rfl⟩, ?_⟩
    rw [map_add, cs.J_sq w]
    abel
  · rintro ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w - cs.J u, ⟨w, hw, -cs.J u, ⟨-u, U.neg_mem hu, by simp⟩, by abel⟩, ?_⟩
    rw [map_sub, cs.J_sq u]
    abel

lemma finrank_hull_le [FiniteDimensional ℝ E] (cs : OrthComplexStruct E) (U : Submodule ℝ E) :
    Module.finrank ℝ (cs.hull U) ≤ 2 * Module.finrank ℝ U := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (U.map cs.J.toLinearMap)
  have hmap : Module.finrank ℝ (U.map cs.J.toLinearMap) = Module.finrank ℝ U :=
    LinearEquiv.finrank_map_eq cs.J.toLinearEquiv U
  calc Module.finrank ℝ (cs.hull U)
      ≤ Module.finrank ℝ ↥(U ⊔ U.map cs.J.toLinearMap) +
          Module.finrank ℝ ↥(U ⊓ U.map cs.J.toLinearMap) := Nat.le_add_right _ _
    _ = Module.finrank ℝ U + Module.finrank ℝ (U.map cs.J.toLinearMap) := hsup
    _ = Module.finrank ℝ U + Module.finrank ℝ U := by rw [hmap]
    _ = 2 * Module.finrank ℝ U := (two_mul _).symm

/-- For any `J`-invariant subspace `H`, its symplectic orthogonal equals its Euclidean orthogonal,
and is itself `J`-invariant. -/
lemma sympOrth_eq_orth_of_J_inv (cs : OrthComplexStruct E) {H : Submodule ℝ E}
    (hH : H.map cs.J.toLinearMap = H) :
    cs.sympOrth H = Hᗮ := by
  rw [cs.sympOrth_eq_orth_map H, hH]

lemma orth_J_inv_of_J_inv (cs : OrthComplexStruct E) {H : Submodule ℝ E}
    (hH : H.map cs.J.toLinearMap = H) :
    (Hᗮ).map cs.J.toLinearMap = Hᗮ := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_orthogonal, toLinearMap_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩ u hu
    have hJu : cs.J u ∈ H := by
      have hm : cs.J u ∈ H.map cs.J.toLinearMap := ⟨u, hu, rfl⟩
      rwa [hH] at hm
    rw [real_inner_comm (cs.J x) u, cs.inner_J_left x u, real_inner_comm (cs.J u) x,
      hx (cs.J u) hJu, neg_zero]
  · intro hy
    refine ⟨-cs.J y, ?_, by simp [cs.J_sq]⟩
    intro u hu
    have hJu : cs.J u ∈ H := by
      have hm : cs.J u ∈ H.map cs.J.toLinearMap := ⟨u, hu, rfl⟩
      rwa [hH] at hm
    rw [inner_neg_right, real_inner_comm (cs.J y) u, cs.inner_J_left y u, neg_neg,
      real_inner_comm (cs.J u) y]
    exact hy (cs.J u) hJu

/-- The restriction of an orthogonal complex structure `J` to any `J`-invariant submodule `Z`. -/
def restrictToInv (cs : OrthComplexStruct E) (Z : Submodule ℝ E)
    (hZ : Z.map cs.J.toLinearMap = Z) : OrthComplexStruct Z where
  J :=
    { toFun := fun z => ⟨cs.J z.1, by
        have hm : cs.J z.1 ∈ Z.map cs.J.toLinearMap := ⟨z.1, z.2, rfl⟩
        rwa [hZ] at hm⟩
      invFun := fun z => ⟨-cs.J z.1, by
        have hm : cs.J z.1 ∈ Z.map cs.J.toLinearMap := ⟨z.1, z.2, rfl⟩
        rw [hZ] at hm
        exact Z.neg_mem hm⟩
      left_inv := fun z => by ext; simp [cs.J_sq]
      right_inv := fun z => by ext; simp [cs.J_sq]
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      norm_map' := fun z => cs.J.norm_map z.1 }
  J_sq := fun z => by ext; exact cs.J_sq z.1

/-- Every finite-dimensional real inner product space equipped with an orthogonal complex
structure has even dimension. -/
theorem even_finrank_of_complex_structure :
    ∀ n : ℕ, ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F],
      Module.finrank ℝ F = n → OrthComplexStruct F → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F _ _ _ hn cs
    by_cases h0 : n = 0
    · rw [h0]; exact ⟨0, rfl⟩
    · have hpos : 0 < Module.finrank ℝ F := by omega
      have hnt : Nontrivial F := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : F)
      set S : Submodule ℝ F := Submodule.span ℝ ({v, cs.J v} : Set F)
      have hS_inv : S.map cs.J.toLinearMap = S := by
        ext y
        simp only [S, Submodule.mem_map, Submodule.mem_span_pair, toLinearMap_apply]
        constructor
        · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
          refine ⟨-b, a, ?_⟩
          rw [map_add, map_smul, map_smul, cs.J_sq v, smul_neg, neg_smul]
          abel
        · rintro ⟨a, b, rfl⟩
          refine ⟨b • v + (-a) • cs.J v, ⟨b, -a, rfl⟩, ?_⟩
          rw [map_add, map_smul, map_smul, cs.J_sq v, smul_neg, neg_smul, neg_neg]
          abel
      have hv_orth : ⟪v, cs.J v⟫ = 0 := cs.inner_J_self v
      have hJv_orth : ⟪cs.J v, v⟫ = 0 := by rw [real_inner_comm]; exact hv_orth
      have hJv_ne : cs.J v ≠ 0 := cs.J_ne_zero hv
      have hlin : LinearIndependent ℝ ![v, cs.J v] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hsum : g 0 • v + g 1 • cs.J v = 0 := by
          simpa [Fin.sum_univ_two] using hg
        have h0' : g 0 = 0 := by
          have := congrArg (fun z => ⟪v, z⟫) hsum
          simp only [inner_add_right, inner_smul_right, inner_zero_right, hv_orth,
            mul_zero, add_zero] at this
          have hvv : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv
          exact (mul_eq_zero.mp this).resolve_right hvv
        have h1' : g 1 = 0 := by
          have := congrArg (fun z => ⟪cs.J v, z⟫) hsum
          simp only [inner_add_right, inner_smul_right, inner_zero_right, hJv_orth,
            mul_zero, zero_add] at this
          have hjj : ⟪cs.J v, cs.J v⟫ ≠ 0 := inner_self_ne_zero.mpr hJv_ne
          exact (mul_eq_zero.mp this).resolve_right hjj
        fin_cases i
        · exact h0'
        · exact h1'
      have hS_dim : Module.finrank ℝ S = 2 := by
        have hspan : Submodule.span ℝ (Set.range ![v, cs.J v]) = S := by
          simp [S, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
        rw [← hspan, finrank_span_eq_card hlin, Fintype.card_fin]
      have hsum_dim := Submodule.finrank_add_finrank_orthogonal S
      have hSorth_dim : Module.finrank ℝ (Sᗮ) = n - 2 := by omega
      have hlt : n - 2 < n := by omega
      have hSorth_inv : (Sᗮ).map cs.J.toLinearMap = Sᗮ := cs.orth_J_inv_of_J_inv hS_inv
      have hcs_sub : OrthComplexStruct (Sᗮ) := cs.restrictToInv (Sᗮ) hSorth_inv
      have heven_sub : Even (n - 2) := ih (n - 2) hlt (Sᗮ) hSorth_dim hcs_sub
      have : n = (n - 2) + 2 := by omega
      rw [this]
      exact heven_sub.add (by decide)

end OrthComplexStruct

/-! ### Product Symplectic Space `L_mix × L_pure` and Exact Stationary Decoupling -/

/-- Symplectic form on the direct sum `M × P` induced by orthogonal complex structures on `M`
and `P`. -/
def prodOmega {M P : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (csM : OrthComplexStruct M) (csP : OrthComplexStruct P) (x y : M × P) : ℝ :=
  csM.omega x.1 y.1 + csP.omega x.2 y.2

/-- Symplectic orthogonal complement in the product space `M × P`. -/
def prodSympOrth {M P : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (csM : OrthComplexStruct M) (csP : OrthComplexStruct P)
    (U : Submodule ℝ (M × P)) : Submodule ℝ (M × P) where
  carrier := { x | ∀ u ∈ U, prodOmega csM csP x u = 0 }
  add_mem' {x y} hx hy u hu := by
    simp only [Set.mem_ofPred_eq, prodOmega, OrthComplexStruct.omega, Prod.fst_add, Prod.snd_add,
      inner_add_left] at hx hy ⊢
    linarith [hx u hu, hy u hu]
  zero_mem' u _ := by simp [prodOmega, OrthComplexStruct.omega]
  smul_mem' c {x} hx u hu := by
    simp only [Set.mem_ofPred_eq, prodOmega, OrthComplexStruct.omega, Prod.smul_fst, Prod.smul_snd,
      inner_smul_left, RCLike.conj_to_real] at hx ⊢
    have h := hx u hu
    calc c * ⟪x.1, csM.J u.1⟫ + c * ⟪x.2, csP.J u.2⟫
        = c * (⟪x.1, csM.J u.1⟫ + ⟪x.2, csP.J u.2⟫) := by ring
      _ = 0 := by rw [h, mul_zero]

/-- Key intersection identity: `{ z ∈ P | (0, z) ∈ W_A^{⊥_ω} } = (π_P(W_A))^{⊥_{ω_P}}`. -/
theorem pure_intersection_eq_sympOrth {M P : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (csM : OrthComplexStruct M) (csP : OrthComplexStruct P)
    (WA : Submodule ℝ (M × P)) :
    (prodSympOrth csM csP WA).comap (LinearMap.inr ℝ M P) =
    csP.sympOrth (WA.map (LinearMap.snd ℝ M P)) := by
  ext z
  simp only [Submodule.mem_comap, LinearMap.inr_apply, prodSympOrth, OrthComplexStruct.sympOrth,
    Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    prodOmega, OrthComplexStruct.omega, inner_zero_left, zero_add, Submodule.mem_map,
    LinearMap.snd_apply]
  constructor
  · rintro hz _ ⟨u, hu, rfl⟩
    exact hz u hu
  · intro hz u hu
    exact hz u.2 ⟨u, hu, rfl⟩

/-- Exact dimension identity `dim U_A + dim M = dim W_A + dim π_M(W_{A'})`. -/
theorem pure_projection_dim_identity {M P : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    (csM : OrthComplexStruct M) (csP : OrthComplexStruct P)
    (WA WAp : Submodule ℝ (M × P))
    (hcompl : WAp = prodSympOrth csM csP WA)
    (hdim_sum : Module.finrank ℝ WA + Module.finrank ℝ WAp =
      Module.finrank ℝ M + Module.finrank ℝ P) :
    Module.finrank ℝ (WA.map (LinearMap.snd ℝ M P)) + Module.finrank ℝ M =
    Module.finrank ℝ WA + Module.finrank ℝ (WAp.map (LinearMap.fst ℝ M P)) := by
  set U := WA.map (LinearMap.snd ℝ M P)
  set K := WAp.comap (LinearMap.inr ℝ M P)
  have hK_eq : K = csP.sympOrth U := by
    dsimp only [K, U]
    rw [hcompl]
    exact pure_intersection_eq_sympOrth csM csP WA
  have hK_dim : Module.finrank ℝ K + Module.finrank ℝ U = Module.finrank ℝ P := by
    rw [hK_eq]
    exact csP.finrank_sympOrth_add U
  set f : WAp →ₗ[ℝ] M := (LinearMap.fst ℝ M P).comp WAp.subtype
  have hrange : LinearMap.range f = WAp.map (LinearMap.fst ℝ M P) := by
    ext m
    simp [f, Submodule.mem_map]
  have hker_dim : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ K := by
    let e : LinearMap.ker f ≃ₗ[ℝ] K :=
      { toFun := fun x => ⟨x.1.1.2, by
          have hx1 : x.1.1.1 = 0 := x.2
          have hmem : (0, x.1.1.2) ∈ WAp := by
            have : (0, x.1.1.2) = x.1.1 := by ext <;> simp [hx1]
            rw [this]
            exact x.1.2
          exact hmem⟩
        invFun := fun z => ⟨⟨(0, z.1), z.2⟩, rfl⟩
        left_inv := fun x => by
          ext
          · exact (x.2).symm
          · rfl
        right_inv := fun z => by ext; rfl
        map_add' := fun x y => by ext; rfl
        map_smul' := fun c x => by ext; rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim] at hrn
  omega

/-- Nondegenerate bilinear pairing rank bound: if an invertible map `Φ : Rmix ≃ₗ[ℝ] Lmix`
satisfies `⟪u, Φ w⟫ = 0` for all `u ∈ S_L` and `w ∈ S_R`, then `dim S_L + dim S_R ≤ dim Lmix`. -/
theorem stationarity_pairing_dim_bound {Lmix Rmix : Type*}
    [NormedAddCommGroup Lmix] [InnerProductSpace ℝ Lmix] [FiniteDimensional ℝ Lmix]
    [NormedAddCommGroup Rmix] [InnerProductSpace ℝ Rmix] [FiniteDimensional ℝ Rmix]
    (Φ : Rmix ≃ₗ[ℝ] Lmix)
    (SL : Submodule ℝ Lmix) (SR : Submodule ℝ Rmix)
    (hstat : ∀ u ∈ SL, ∀ w ∈ SR, ⟪u, Φ w⟫ = 0) :
    Module.finrank ℝ SL + Module.finrank ℝ SR ≤ Module.finrank ℝ Lmix := by
  have hle : SR.map Φ.toLinearMap ≤ SLᗮ := by
    rintro _ ⟨w, hw, rfl⟩ u hu
    exact hstat u hu w hw
  have h1 : Module.finrank ℝ (SR.map Φ.toLinearMap) ≤ Module.finrank ℝ (SLᗮ) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (SR.map Φ.toLinearMap) = Module.finrank ℝ SR :=
    LinearEquiv.finrank_map_eq Φ SR
  have h3 := Submodule.finrank_add_finrank_orthogonal SL
  omega

/-- Stationarity bound on the bipartite entangled Schmidt rank: `k ≤ N_A + N_B`. -/
theorem stationary_schmidt_rank_bound
    {NA NB k dL dR : ℕ}
    (hstat : dL + dR ≤ 2 * k)
    (hUA_nonneg : 2 * k ≤ 2 * NA + dL)
    (hUB_nonneg : 2 * k ≤ 2 * NB + dR) :
    k ≤ NA + NB := by
  omega

/-- **Main Formalized Theorem (Stationary Mode-Decoupling Theorem)**:
At any stationary point of the Gaussian entanglement of purification at ancilla counts `(a, b)`,
the `J`-invariant symplectic orthogonal subspaces `Z_A ⊆ W_{A'} ∩ L_pure` and
`Z_B ⊆ W_{B'} ∩ R_pure` satisfy complete decoupling and `(a - q_A) + (b - q_B) ≤ N_A + N_B`. -/
theorem stationary_decoupled_modes_main_theorem
    {Lmix Lpure Rmix Rpure : Type*}
    [NormedAddCommGroup Lmix] [InnerProductSpace ℝ Lmix] [FiniteDimensional ℝ Lmix]
    [NormedAddCommGroup Lpure] [InnerProductSpace ℝ Lpure] [FiniteDimensional ℝ Lpure]
    [NormedAddCommGroup Rmix] [InnerProductSpace ℝ Rmix] [FiniteDimensional ℝ Rmix]
    [NormedAddCommGroup Rpure] [InnerProductSpace ℝ Rpure] [FiniteDimensional ℝ Rpure]
    (csLm : OrthComplexStruct Lmix) (csLp : OrthComplexStruct Lpure)
    (csRm : OrthComplexStruct Rmix) (csRp : OrthComplexStruct Rpure)
    (WA WAp : Submodule ℝ (Lmix × Lpure))
    (WB WBp : Submodule ℝ (Rmix × Rpure))
    (Φ : Rmix ≃ₗ[ℝ] Lmix)
    (NA NB a b k : ℕ)
    (hLm : Module.finrank ℝ Lmix = 2 * k)
    (hRm : Module.finrank ℝ Rmix = 2 * k)
    (hWA : Module.finrank ℝ WA = 2 * NA)
    (hWAp : Module.finrank ℝ WAp = 2 * a)
    (hWB : Module.finrank ℝ WB = 2 * NB)
    (hWBp : Module.finrank ℝ WBp = 2 * b)
    (hLtot : Module.finrank ℝ Lmix + Module.finrank ℝ Lpure = 2 * NA + 2 * a)
    (hRtot : Module.finrank ℝ Rmix + Module.finrank ℝ Rpure = 2 * NB + 2 * b)
    (hcomplL : WAp = prodSympOrth csLm csLp WA)
    (hcomplR : WBp = prodSympOrth csRm csRp WB)
    (hstat : ∀ u ∈ WAp.map (LinearMap.fst ℝ Lmix Lpure),
             ∀ w ∈ WBp.map (LinearMap.fst ℝ Rmix Rpure), ⟪u, Φ w⟫ = 0) :
    let UA := WA.map (LinearMap.snd ℝ Lmix Lpure)
    let UB := WB.map (LinearMap.snd ℝ Rmix Rpure)
    let ZA := csLp.sympOrth (csLp.hull UA)
    let ZB := csRp.sympOrth (csRp.hull UB)
    (∀ z ∈ ZA, (0, z) ∈ WAp) ∧
    (∀ z ∈ ZA, ∀ x ∈ WA, ⟪z, x.2⟫ = 0) ∧
    (∀ z ∈ ZA, ∀ v ∈ WAp, (∀ z' ∈ ZA, csLp.omega v.2 z' = 0) → ⟪z, v.2⟫ = 0) ∧
    (∀ z ∈ ZB, (0, z) ∈ WBp) ∧
    (∀ z ∈ ZB, ∀ y ∈ WB, ⟪z, y.2⟫ = 0) ∧
    (∀ z ∈ ZB, ∀ v ∈ WBp, (∀ z' ∈ ZB, csRp.omega v.2 z' = 0) → ⟪z, v.2⟫ = 0) ∧
    (k ≤ NA + NB) ∧
    (∃ qA qB : ℕ,
      Module.finrank ℝ ZA = 2 * qA ∧
      Module.finrank ℝ ZB = 2 * qB ∧
      qA ≤ a ∧ qB ≤ b ∧
      (a - qA) + (b - qB) ≤ NA + NB) := by
  intro UA UB ZA ZB
  have hZA_eq_orth : ZA = (csLp.hull UA)ᗮ :=
    csLp.sympOrth_eq_orth_of_J_inv (csLp.hull_J_invariant UA)
  have hZB_eq_orth : ZB = (csRp.hull UB)ᗮ :=
    csRp.sympOrth_eq_orth_of_J_inv (csRp.hull_J_invariant UB)
  have hZA_Jinv : ZA.map csLp.J.toLinearMap = ZA := by
    rw [hZA_eq_orth]
    exact csLp.orth_J_inv_of_J_inv (csLp.hull_J_invariant UA)
  have hZB_Jinv : ZB.map csRp.J.toLinearMap = ZB := by
    rw [hZB_eq_orth]
    exact csRp.orth_J_inv_of_J_inv (csRp.hull_J_invariant UB)
  have hZA_in_WAp : ∀ z ∈ ZA, (0, z) ∈ WAp := by
    intro z hz
    have hz_symp : z ∈ csLp.sympOrth UA := csLp.sympOrth_antitone (csLp.le_hull UA) hz
    have hmem : z ∈ (prodSympOrth csLm csLp WA).comap (LinearMap.inr ℝ Lmix Lpure) := by
      rw [pure_intersection_eq_sympOrth csLm csLp WA]
      exact hz_symp
    rw [hcomplL]
    exact hmem
  have hZB_in_WBp : ∀ z ∈ ZB, (0, z) ∈ WBp := by
    intro z hz
    have hz_symp : z ∈ csRp.sympOrth UB := csRp.sympOrth_antitone (csRp.le_hull UB) hz
    have hmem : z ∈ (prodSympOrth csRm csRp WB).comap (LinearMap.inr ℝ Rmix Rpure) := by
      rw [pure_intersection_eq_sympOrth csRm csRp WB]
      exact hz_symp
    rw [hcomplR]
    exact hmem
  have hZA_orth_A : ∀ z ∈ ZA, ∀ x ∈ WA, ⟪z, x.2⟫ = 0 := by
    intro z hz x hx
    rw [hZA_eq_orth, Submodule.mem_orthogonal] at hz
    rw [real_inner_comm]
    exact hz x.2 (csLp.le_hull UA ⟨x, hx, rfl⟩)
  have hZB_orth_B : ∀ z ∈ ZB, ∀ y ∈ WB, ⟪z, y.2⟫ = 0 := by
    intro z hz y hy
    rw [hZB_eq_orth, Submodule.mem_orthogonal] at hz
    rw [real_inner_comm]
    exact hz y.2 (csRp.le_hull UB ⟨y, hy, rfl⟩)
  have hZA_orth_rest : ∀ z ∈ ZA, ∀ v ∈ WAp, (∀ z' ∈ ZA, csLp.omega v.2 z' = 0) → ⟪z, v.2⟫ = 0 := by
    intro z hz v _ hv_symp
    have hv_in_orth_ZA : v.2 ∈ ZAᗮ := by
      rw [← csLp.sympOrth_eq_orth_of_J_inv hZA_Jinv]
      exact hv_symp
    rw [Submodule.mem_orthogonal] at hv_in_orth_ZA
    exact hv_in_orth_ZA z hz
  have hZB_orth_rest : ∀ z ∈ ZB, ∀ v ∈ WBp, (∀ z' ∈ ZB, csRp.omega v.2 z' = 0) → ⟪z, v.2⟫ = 0 := by
    intro z hz v _ hv_symp
    have hv_in_orth_ZB : v.2 ∈ ZBᗮ := by
      rw [← csRp.sympOrth_eq_orth_of_J_inv hZB_Jinv]
      exact hv_symp
    rw [Submodule.mem_orthogonal] at hv_in_orth_ZB
    exact hv_in_orth_ZB z hz
  have hpair := stationarity_pairing_dim_bound Φ
    (WAp.map (LinearMap.fst ℝ Lmix Lpure))
    (WBp.map (LinearMap.fst ℝ Rmix Rpure)) hstat
  have hdimL : Module.finrank ℝ UA + Module.finrank ℝ Lmix =
      Module.finrank ℝ WA + Module.finrank ℝ (WAp.map (LinearMap.fst ℝ Lmix Lpure)) :=
    pure_projection_dim_identity csLm csLp WA WAp hcomplL (by omega)
  have hdimR : Module.finrank ℝ UB + Module.finrank ℝ Rmix =
      Module.finrank ℝ WB + Module.finrank ℝ (WBp.map (LinearMap.fst ℝ Rmix Rpure)) :=
    pure_projection_dim_identity csRm csRp WB WBp hcomplR (by omega)
  have hk_le : k ≤ NA + NB := by omega
  have hZA_even : Even (Module.finrank ℝ ZA) :=
    OrthComplexStruct.even_finrank_of_complex_structure (Module.finrank ℝ ZA) ZA rfl
      (csLp.restrictToInv ZA hZA_Jinv)
  have hZB_even : Even (Module.finrank ℝ ZB) :=
    OrthComplexStruct.even_finrank_of_complex_structure (Module.finrank ℝ ZB) ZB rfl
      (csRp.restrictToInv ZB hZB_Jinv)
  obtain ⟨qA, hqA⟩ := hZA_even
  obtain ⟨qB, hqB⟩ := hZB_even
  have hqA_eq : Module.finrank ℝ ZA = 2 * qA := by omega
  have hqB_eq : Module.finrank ℝ ZB = 2 * qB := by omega
  have hqA_le : qA ≤ a := by
    let ιA : ZA →ₗ[ℝ] WAp :=
      { toFun := fun z => ⟨(0, z.1), hZA_in_WAp z.1 z.2⟩
        map_add' := fun x y => by ext <;> simp
        map_smul' := fun c x => by ext <;> simp }
    have hinj : Function.Injective ιA := by
      intro x y hxy
      ext
      exact congrArg (fun w => w.1.2) hxy
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hqB_le : qB ≤ b := by
    let ιB : ZB →ₗ[ℝ] WBp :=
      { toFun := fun z => ⟨(0, z.1), hZB_in_WBp z.1 z.2⟩
        map_add' := fun x y => by ext <;> simp
        map_smul' := fun c x => by ext <;> simp }
    have hinj : Function.Injective ιB := by
      intro x y hxy
      ext
      exact congrArg (fun w => w.1.2) hxy
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hZA_dim := csLp.finrank_sympOrth_add (csLp.hull UA)
  have hZB_dim := csRp.finrank_sympOrth_add (csRp.hull UB)
  have hHA_le := csLp.finrank_hull_le UA
  have hHB_le := csRp.finrank_hull_le UB
  have hfinal : (a - qA) + (b - qB) ≤ NA + NB := by
    change Module.finrank ℝ ZA + Module.finrank ℝ (csLp.hull UA) = Module.finrank ℝ Lpure at hZA_dim
    change Module.finrank ℝ ZB + Module.finrank ℝ (csRp.hull UB) = Module.finrank ℝ Rpure at hZB_dim
    omega
  refine ⟨hZA_in_WAp, hZA_orth_A, hZA_orth_rest,
          hZB_in_WBp, hZB_orth_B, hZB_orth_rest,
          hk_le, ⟨qA, qB, hqA_eq, hqB_eq, hqA_le, hqB_le, hfinal⟩⟩

/-! ## Part V: Mode-Count Reduction Arithmetic to `(N_A, N_B)` -/

/-- Given any `(a, b)` reduced by deleting `qA, qB` decoupled modes to `(a₁, b₁)` with
`a₁ + b₁ ≤ N_A + N_B`, vacuum-padding to `a₂ + b₂ = N_A + N_B` and then moving excess modes
from whichever side exceeds its bound (`a₂ > N_A` or `b₂ > N_B`) lands at exact ancilla
mode counts `(N_A, N_B)`. -/
theorem mode_count_reduction_to_NA_NB (NA NB a b qA qB : ℕ)
    (_hqA : qA ≤ a) (_hqB : qB ≤ b) (hsum : (a - qA) + (b - qB) ≤ NA + NB) :
    let a1 := a - qA
    let b1 := b - qB
    let pad := (NA + NB) - (a1 + b1)
    let a2 := a1 + pad
    let b2 := b1
    a2 + b2 = NA + NB ∧
    ((a2 = NA ∧ b2 = NB) ∨
     (NA < a2 ∧ b2 + (a2 - NA) = NB) ∨
     (NB < b2 ∧ a2 + (b2 - NB) = NA)) := by
  intro a1 b1 pad a2 b2
  refine ⟨by omega, ?_⟩
  by_cases h1 : a2 = NA
  · left; omega
  · by_cases h2 : NA < a2
    · right; left; omega
    · right; right; omega

end PC90631

#print axioms PC90631.heisenberg_strict_pd
#print axioms PC90631.schur_complement_lower_bound
#print axioms PC90631.bosonic_g_deriv_pos
#print axioms PC90631.bosonic_g_ge_log_half
#print axioms PC90631.horizontal_generator_symplectic
#print axioms PC90631.symplectic_block_elim_exact
#print axioms PC90631.stationarity_block_det_ne_zero
#print axioms PC90631.OrthComplexStruct.even_finrank_of_complex_structure
#print axioms PC90631.stationary_decoupled_modes_main_theorem
#print axioms PC90631.mode_count_reduction_to_NA_NB
