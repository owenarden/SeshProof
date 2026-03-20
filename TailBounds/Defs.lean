import Mathlib

/-!
# Definitions for the Seshadhri Tail Bound

Core definitions and algebraic identities for the quadratic statistic
  T_n = ∑ Xᵢ(Xᵢ - 1)
where X₁, …, Xₙ are independent Poisson(c/√n) random variables.

Reference: "Tail Bounds for a Quadratic Statistic of Sparse Poisson Variables"
by C. Seshadhri.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace TailBounds

-- ============================================================
-- Core definitions
-- ============================================================

/-- The quadratic functional x ↦ x(x-1), cast to ℝ.
    This is the second falling factorial (x)₂. -/
def quadFunc (x : ℕ) : ℝ := (x : ℝ) * ((x : ℝ) - 1)

/-- The quadratic statistic T_n(ω) = ∑ᵢ ωᵢ(ωᵢ - 1) on the product space. -/
def T (n : ℕ) (ω : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, quadFunc (ω i)

/-- The mean μ_n = c². -/
def mu (c : ℝ) : ℝ := c ^ 2

/-- The variance σ²_n = 2c² + 4c³/√n. -/
def sigmaSq (c : ℝ) (n : ℕ) : ℝ :=
  2 * c ^ 2 + 4 * c ^ 3 / Real.sqrt n

/-- The standard deviation σ_n = √(2c² + 4c³/√n). -/
def sigma (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (sigmaSq c n)

/-- The Poisson rate parameter λ = c/√n as an NNReal,
    valid when c ≥ 0 and n ≥ 1. -/
def lambdaNNReal (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : ℝ≥0 :=
  ⟨c / Real.sqrt n, div_nonneg hc (Real.sqrt_nonneg n)⟩

/-- The product Poisson measure on (Fin n → ℕ): each coordinate iid Poi(λ). -/
def poissonProduct (r : ℝ≥0) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi (fun _ => poissonMeasure r)

-- ============================================================
-- Algebraic identities (Section 3.1)
-- ============================================================

/-- **Key identity**: (x(x-1))² = x(x-1)(x-2)(x-3) + 4·x(x-1)(x-2) + 2·x(x-1).

    In terms of falling factorials: (x)₂² = (x)₄ + 4(x)₃ + 2(x)₂.
    This decomposes E[(X(X-1))²] into a sum of factorial moments. -/
theorem falling_factorial_sq_decomp (x : ℝ) :
    (x * (x - 1)) ^ 2 =
      x * (x - 1) * (x - 2) * (x - 3) +
      4 * (x * (x - 1) * (x - 2)) +
      2 * (x * (x - 1)) := by
  ring

/-- The variance of X(X-1) decomposes as:
    E[(X(X-1))²] - (E[X(X-1)])² = (λ⁴+4λ³+2λ²) - λ⁴ = 4λ³ + 2λ².
    This is the algebraic step showing Var = 4λ³ + 2λ². -/
theorem variance_formula (l : ℝ) :
    (l ^ 4 + 4 * l ^ 3 + 2 * l ^ 2) - (l ^ 2) ^ 2 =
      4 * l ^ 3 + 2 * l ^ 2 := by
  ring

-- ============================================================
-- Algebraic simplifications for μ_n and σ²_n (Section 3.1)
-- ============================================================

/-- μ_n = n · λ² = c² when λ = c/√n (for n ≥ 1). -/
theorem mean_simplify (c : ℝ) (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * (c / Real.sqrt n) ^ 2 = c ^ 2 := by
  have hsn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg' n)]
  field_simp

/-- σ²_n = n(4λ³ + 2λ²) = 2c² + 4c³/√n when λ = c/√n (for n ≥ 1). -/
theorem variance_simplify (c : ℝ) (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * (4 * (c / Real.sqrt n) ^ 3 + 2 * (c / Real.sqrt n) ^ 2) =
      2 * c ^ 2 + 4 * c ^ 3 / Real.sqrt n := by
  have hsn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg' n)]
  ring

-- ============================================================
-- The generating function identity (Section 3.3)
-- ============================================================

/-- The tail of the exponential series: ∑_{j≥2} y^j / j! = exp(y) - 1 - y. -/
private lemma exp_tail_eq (y : ℝ) :
    (∑' (j : ℕ), if 2 ≤ j then y ^ j / (j.factorial : ℝ) else 0) =
      Real.exp y - 1 - y := by
  have hsumm : Summable (fun j : ℕ => y ^ j / (j.factorial : ℝ)) :=
    Real.summable_pow_div_factorial y
  have hsumm_ite : ∀ (g : ℕ → ℝ),
      (∀ j, ‖g j‖ ≤ ‖y ^ j / (j.factorial : ℝ)‖) → Summable g :=
    fun _ hg => hsumm.norm.of_norm_bounded hg
  have hexp : Real.exp y = ∑' (j : ℕ), y ^ j / (j.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp y).tsum_eq.symm
  have hsumm1 : Summable
      (fun j : ℕ => if j = 0 then (0 : ℝ)
        else y ^ j / (j.factorial : ℝ)) :=
    hsumm_ite _ (fun j => by
      split_ifs with h
      · simp [abs_nonneg, Nat.cast_nonneg, pow_nonneg, div_nonneg]
      · exact le_refl _)
  have hpeel0 := hsumm.tsum_eq_add_tsum_ite (0 : ℕ)
  have hpeel1 := hsumm1.tsum_eq_add_tsum_ite (1 : ℕ)
  have hcongr : ∀ j : ℕ,
      (if j = 1 then (0 : ℝ)
        else if j = 0 then 0
        else y ^ j / (j.factorial : ℝ)) =
      if 2 ≤ j then y ^ j / (j.factorial : ℝ) else 0 := by
    intro j; rcases j with _ | _ | j <;> simp
  rw [hexp, hpeel0, hpeel1]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one]
  rw [tsum_congr hcongr]
  ring

/-- The generating function identity: F_c(x) = exp(e^{cx} - 1 - cx).
    This is used in the upper bound proof to control the coefficients A_s^{(c)}. -/
theorem generating_function_identity (c x : ℝ) :
    Real.exp (Real.exp (c * x) - 1 - c * x) =
      ∑' (m : ℕ), (∑' (j : ℕ), if 2 ≤ j then (c * x) ^ j / j.factorial else 0) ^ m /
        m.factorial := by
  conv_lhs => rw [← exp_tail_eq (c * x)]
  set y := ∑' (j : ℕ), if 2 ≤ j then (c * x) ^ j / ↑(j.factorial) else 0
  rw [Real.exp_eq_exp_ℝ]
  exact ((NormedSpace.expSeries_div_hasSum_exp y).tsum_eq).symm

end TailBounds
