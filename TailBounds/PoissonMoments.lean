import Mathlib
import TailBounds.Defs

/-!
# Poisson Factorial Moments

The key ingredient for computing E[T_n] and Var(T_n) is the Poisson factorial moment:
  E[(X)_m] = λ^m   for X ~ Poi(λ).

We prove the cases m = 2, 3, 4 needed for the mean and variance computation,
and derive E[X(X-1)] = λ² and E[(X(X-1))²] = λ⁴ + 4λ³ + 2λ².

Reference: Section 3.1 of Seshadhri.
-/

open MeasureTheory ProbabilityTheory MeasureTheory.Measure Finset
open scoped ENNReal NNReal

noncomputable section

namespace TailBounds

private lemma hasSum_exp_series (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r

private lemma poissonPMF_toReal (r : ℝ≥0) (n : ℕ) :
    (poissonPMF r n).toReal = poissonPMFReal r n := by
  simp only [poissonPMF]
  exact ENNReal.toReal_ofReal poissonPMFReal_nonneg

-- Shifted HasSum lemmas

private lemma hasSum_shifted_2 (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      poissonPMFReal r (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1)))
      ((r : ℝ) ^ 2) := by
  have key : ∀ n : ℕ,
      poissonPMFReal r (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
    intro n; simp only [poissonPMFReal]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.add_comm n 2, pow_add]
    have h : ((2 + n : ℕ).factorial : ℝ) = (n + 2 : ℝ) * (n + 1 : ℝ) * (n.factorial : ℝ) := by
      have h1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      have h2 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      rw [Nat.add_comm 2 n, h2, h1]
      push_cast; ring
    rw [h]
    field_simp [hn]
  simp_rw [key, show ∀ n, Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 * ((r : ℝ) ^ n / (n.factorial : ℝ)) =
      Real.exp (-(r : ℝ)) * ((r : ℝ) ^ 2 * ((r : ℝ) ^ n / (n.factorial : ℝ))) from
    fun n => mul_assoc _ _ _]
  have hseries := (hasSum_exp_series (r : ℝ)).mul_left ((r : ℝ) ^ 2) |>.mul_left (Real.exp (-(r : ℝ)))
  convert hseries using 1
  have h1 : Real.exp (-(↑r : ℝ)) * Real.exp (↑r) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : (↑r : ℝ) ^ 2 * Real.exp ↑r = Real.exp ↑r * ((↑r : ℝ) ^ 2) := by ring
  rw [h2, ← mul_assoc, h1, one_mul]

private lemma hasSum_shifted_3 (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      poissonPMFReal r (n + 3) * (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1)))
      ((r : ℝ) ^ 3) := by
  have key : ∀ n : ℕ,
      poissonPMFReal r (n + 3) * (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ 3 * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
    intro n; simp only [poissonPMFReal]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.add_comm n 3, pow_add]
    have h : ((3 + n : ℕ).factorial : ℝ) = (n + 3 : ℝ) * (n + 2 : ℝ) * (n + 1 : ℝ) * (n.factorial : ℝ) := by
      have h1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      have h2 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      have h3 : (n + 3).factorial = (n + 3) * (n + 2).factorial := Nat.factorial_succ (n + 2)
      rw [Nat.add_comm 3 n, h3, h2, h1]
      push_cast; ring
    rw [h]
    field_simp [hn]
  simp_rw [key, show ∀ n, Real.exp (-(r : ℝ)) * (r : ℝ) ^ 3 * ((r : ℝ) ^ n / (n.factorial : ℝ)) =
      Real.exp (-(r : ℝ)) * ((r : ℝ) ^ 3 * ((r : ℝ) ^ n / (n.factorial : ℝ))) from
    fun n => mul_assoc _ _ _]
  have hseries := (hasSum_exp_series (r : ℝ)).mul_left ((r : ℝ) ^ 3) |>.mul_left (Real.exp (-(r : ℝ)))
  convert hseries using 1
  have h1 : Real.exp (-(↑r : ℝ)) * Real.exp (↑r) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : (↑r : ℝ) ^ 3 * Real.exp ↑r = Real.exp ↑r * ((↑r : ℝ) ^ 3) := by ring
  rw [h2, ← mul_assoc, h1, one_mul]

private lemma hasSum_shifted_4 (r : ℝ≥0) :
    HasSum (fun n : ℕ =>
      poissonPMFReal r (n + 4) *
        (((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1)))
      ((r : ℝ) ^ 4) := by
  have key : ∀ n : ℕ,
      poissonPMFReal r (n + 4) *
        (((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ 4 * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
    intro n; simp only [poissonPMFReal]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.add_comm n 4, pow_add]
    have h : ((4 + n : ℕ).factorial : ℝ) =
        (n + 4 : ℝ) * (n + 3 : ℝ) * (n + 2 : ℝ) * (n + 1 : ℝ) * (n.factorial : ℝ) := by
      have h1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      have h2 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      have h3 : (n + 3).factorial = (n + 3) * (n + 2).factorial := Nat.factorial_succ (n + 2)
      have h4 : (n + 4).factorial = (n + 4) * (n + 3).factorial := Nat.factorial_succ (n + 3)
      rw [Nat.add_comm 4 n, h4, h3, h2, h1]
      push_cast; ring
    rw [h]
    field_simp [hn]
  simp_rw [key, show ∀ n, Real.exp (-(r : ℝ)) * (r : ℝ) ^ 4 * ((r : ℝ) ^ n / (n.factorial : ℝ)) =
      Real.exp (-(r : ℝ)) * ((r : ℝ) ^ 4 * ((r : ℝ) ^ n / (n.factorial : ℝ))) from
    fun n => mul_assoc _ _ _]
  have hseries := (hasSum_exp_series (r : ℝ)).mul_left ((r : ℝ) ^ 4) |>.mul_left (Real.exp (-(r : ℝ)))
  convert hseries using 1
  have h1 : Real.exp (-(↑r : ℝ)) * Real.exp (↑r) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : (↑r : ℝ) ^ 4 * Real.exp ↑r = Real.exp ↑r * ((↑r : ℝ) ^ 4) := by ring
  rw [h2, ← mul_assoc, h1, one_mul]

-- Unshifted HasSum via shift

private lemma hasSum_falling_2 (r : ℝ≥0) :
    HasSum (fun n : ℕ => poissonPMFReal r n * ((n : ℝ) * ((n : ℝ) - 1)))
      ((r : ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have sum_eq : ∑ i ∈ Finset.range 2, poissonPMFReal r i * ((i : ℝ) * ((i : ℝ) - 1)) = 0 := by
    simp [Finset.range, Finset.sum_insert]
  rw [sum_eq, sub_zero]
  have hrw : ∀ n : ℕ, poissonPMFReal r (n + 2) * (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) =
      poissonPMFReal r (n + 2) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
    intro n; push_cast; ring_nf
  simp_rw [hrw]
  exact hasSum_shifted_2 r

-- Unshifted HasSum: m=3

private lemma hasSum_falling_3 (r : ℝ≥0) :
    HasSum (fun n : ℕ => poissonPMFReal r n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)))
      ((r : ℝ) ^ 3) := by
  rw [← hasSum_nat_add_iff' 3]
  have sum_eq : ∑ i ∈ Finset.range 3, poissonPMFReal r i *
      ((i : ℝ) * ((i : ℝ) - 1) * ((i : ℝ) - 2)) = 0 := by
    simp [Finset.range, Finset.sum_insert]
  rw [sum_eq, sub_zero]
  have hrw : ∀ n : ℕ, poissonPMFReal r (n + 3) *
      (((n + 3 : ℕ) : ℝ) * (((n + 3 : ℕ) : ℝ) - 1) * (((n + 3 : ℕ) : ℝ) - 2)) =
      poissonPMFReal r (n + 3) * (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
    intro n; push_cast; ring_nf
  simp_rw [hrw]
  exact hasSum_shifted_3 r

-- Unshifted HasSum: m=4

private lemma hasSum_falling_4 (r : ℝ≥0) :
    HasSum (fun n : ℕ => poissonPMFReal r n *
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)))
      ((r : ℝ) ^ 4) := by
  rw [← hasSum_nat_add_iff' 4]
  have sum_eq : ∑ i ∈ Finset.range 4, poissonPMFReal r i *
      ((i : ℝ) * ((i : ℝ) - 1) * ((i : ℝ) - 2) * ((i : ℝ) - 3)) = 0 := by
    simp [Finset.range, Finset.sum_insert]
  rw [sum_eq, sub_zero]
  have hrw : ∀ n : ℕ, poissonPMFReal r (n + 4) *
      (((n + 4 : ℕ) : ℝ) * (((n + 4 : ℕ) : ℝ) - 1) * (((n + 4 : ℕ) : ℝ) - 2) *
       (((n + 4 : ℕ) : ℝ) - 3)) =
      poissonPMFReal r (n + 4) *
        (((n : ℝ) + 4) * ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) := by
    intro n; push_cast; ring_nf
  simp_rw [hrw]
  exact hasSum_shifted_4 r

-- HasSum for (quadFunc)^2 via decomposition

private lemma hasSum_quadFunc_sq (r : ℝ≥0) :
    HasSum (fun n : ℕ => poissonPMFReal r n * (quadFunc n) ^ 2)
      ((r : ℝ) ^ 4 + 4 * (r : ℝ) ^ 3 + 2 * (r : ℝ) ^ 2) := by
  have decomp : ∀ n : ℕ, poissonPMFReal r n * (quadFunc n) ^ 2 =
      poissonPMFReal r n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
      4 * (poissonPMFReal r n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) +
      2 * (poissonPMFReal r n * ((n : ℝ) * ((n : ℝ) - 1))) := by
    intro n; simp only [quadFunc]; ring
  simp_rw [decomp]
  exact ((hasSum_falling_4 r).add
    ((hasSum_falling_3 r).const_smul 4)).add
    ((hasSum_falling_2 r).const_smul 2)

-- ============================================================
-- Integrability via HasSum
-- ============================================================

private lemma integrable_of_poisson_hasSum (r : ℝ≥0) (f : ℕ → ℝ) (s : ℝ)
    (hs : HasSum (fun n => poissonPMFReal r n * f n) s) :
    Integrable f (poissonMeasure r) := by
  rw [poissonMeasure]
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [show (∑' x, (‖f x‖₊ : ℝ≥0∞) * poissonPMF r x) =
      ∑' x, (⟨poissonPMFReal r x * ‖f x‖,
        mul_nonneg poissonPMFReal_nonneg (norm_nonneg _)⟩ : ℝ≥0) from by
    congr 1; ext x
    rw [show (⟨poissonPMFReal r x * ‖f x‖, _⟩ : ℝ≥0) =
        ⟨poissonPMFReal r x, poissonPMFReal_nonneg⟩ * ‖f x‖₊ from by
      ext; simp [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]]
    simp only [ENNReal.coe_mul, mul_comm]
    congr 1
    simp [poissonPMF, ENNReal.ofReal_eq_coe_nnreal]]
  rw [ENNReal.tsum_coe_ne_top_iff_summable.symm.mpr]
  · exact ENNReal.coe_ne_top
  · exact (hs.norm.abs.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => by rw [abs_mul, abs_of_nonneg poissonPMFReal_nonneg,
        Real.norm_eq_abs, abs_abs])).toNNReal (fun _ => by positivity)

/-- quadFunc is integrable with respect to the Poisson measure. -/
theorem poisson_quadFunc_integrable (r : ℝ≥0) :
    Integrable (fun x : ℕ => quadFunc x) (poissonMeasure r) :=
  integrable_of_poisson_hasSum r _ _ (by simp_rw [quadFunc]; exact hasSum_falling_2 r)

-- ============================================================
-- Poisson integral = tsum of poissonPMFReal weights
-- ============================================================

private lemma poisson_integral_tsum (r : ℝ≥0) (f : ℕ → ℝ)
    (hf : Integrable f (poissonMeasure r)) :
    ∫ x, f x ∂(poissonMeasure r) = ∑' n, poissonPMFReal r n * f n := by
  rw [poissonMeasure, PMF.integral_eq_tsum _ _ (by rwa [poissonMeasure] at hf)]
  simp_rw [poissonPMF_toReal, smul_eq_mul]

-- ============================================================
-- Poisson factorial moments
-- ============================================================

/-- **Poisson factorial moment** (m = 2): E[X(X-1)] = r^2 -/
theorem poisson_factorial_moment_2 (r : ℝ≥0) :
    ∫ x : ℕ, quadFunc x ∂(poissonMeasure r) = (r : ℝ) ^ 2 := by
  rw [poisson_integral_tsum r _ (poisson_quadFunc_integrable r)]
  simp_rw [quadFunc]
  exact (hasSum_falling_2 r).tsum_eq

/-- **Poisson factorial moment** (m = 3): E[X(X-1)(X-2)] = r^3 -/
theorem poisson_factorial_moment_3 (r : ℝ≥0) :
    ∫ x : ℕ, ((x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2)) ∂(poissonMeasure r) =
      (r : ℝ) ^ 3 := by
  rw [poisson_integral_tsum r _
    (integrable_of_poisson_hasSum r _ _ (hasSum_falling_3 r))]
  exact (hasSum_falling_3 r).tsum_eq

/-- **Poisson factorial moment** (m = 4): E[X(X-1)(X-2)(X-3)] = r^4 -/
theorem poisson_factorial_moment_4 (r : ℝ≥0) :
    ∫ x : ℕ, ((x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) * ((x : ℝ) - 3))
      ∂(poissonMeasure r) = (r : ℝ) ^ 4 := by
  rw [poisson_integral_tsum r _
    (integrable_of_poisson_hasSum r _ _ (hasSum_falling_4 r))]
  exact (hasSum_falling_4 r).tsum_eq

-- ============================================================
-- Second moment of quadFunc
-- ============================================================

/-- E[(X(X-1))^2] = r^4 + 4*r^3 + 2*r^2 -/
theorem poisson_quadFunc_second_moment (r : ℝ≥0) :
    ∫ x : ℕ, (quadFunc x) ^ 2 ∂(poissonMeasure r) =
      (r : ℝ) ^ 4 + 4 * (r : ℝ) ^ 3 + 2 * (r : ℝ) ^ 2 := by
  rw [poisson_integral_tsum r _
    (integrable_of_poisson_hasSum r _ _ (hasSum_quadFunc_sq r))]
  exact (hasSum_quadFunc_sq r).tsum_eq

-- ============================================================
-- MemLp and Variance
-- ============================================================

/-- quadFunc is in L^2 with respect to the Poisson measure. -/
theorem poisson_quadFunc_memLp (r : ℝ≥0) :
    MemLp (fun x : ℕ => quadFunc x) 2 (poissonMeasure r) := by
  rw [memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))]
  exact integrable_of_poisson_hasSum r _ _ (hasSum_quadFunc_sq r)

/-- Var(X(X-1)) = 4*r^3 + 2*r^2 -/
theorem poisson_quadFunc_variance (r : ℝ≥0) :
    variance (fun x : ℕ => quadFunc x) (poissonMeasure r) =
      4 * (r : ℝ) ^ 3 + 2 * (r : ℝ) ^ 2 := by
  rw [variance_eq_sub (poisson_quadFunc_memLp r)]
  rw [poisson_factorial_moment_2 r]
  have : (poissonMeasure r)[(fun x : ℕ => quadFunc x) ^ 2] =
      (r : ℝ) ^ 4 + 4 * (r : ℝ) ^ 3 + 2 * (r : ℝ) ^ 2 := by
    change ∫ x, ((fun x : ℕ => quadFunc x) ^ 2) x ∂poissonMeasure r = _
    simp only [Pi.pow_apply]
    exact poisson_quadFunc_second_moment r
  rw [this]
  ring

end TailBounds
