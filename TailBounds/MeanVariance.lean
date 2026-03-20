import Mathlib
import TailBounds.Defs
import TailBounds.PoissonMoments

/-!
# Mean and Variance of T_n

We prove that for T_n = ∑ Xᵢ(Xᵢ - 1) with Xᵢ iid ~ Poi(c/√n):
  μ_n = E[T_n] = c²
  σ²_n = Var(T_n) = 2c² + 4c³/√n

The computation uses:
1. Linearity of expectation and independence for the sum.
2. The Poisson factorial moments from `PoissonMoments.lean`.
3. Algebraic simplifications from `Defs.lean`.

Reference: Section 3.1 of Seshadhri.
-/

open MeasureTheory ProbabilityTheory MeasureTheory.Measure Finset
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

namespace TailBounds

-- ============================================================
-- Mean of T_n
-- ============================================================

/-- **Mean of T_n**: E[T_n] = c² (uniform in n ≥ 1).

    By linearity: E[T_n] = n · E[X₁(X₁-1)] = n · λ² = n · (c/√n)² = c².
    The algebraic step is `mean_simplify`. -/
theorem mean_Tn (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 0 < n) :
    let r := lambdaNNReal c hc n
    ∫ ω : Fin n → ℕ, T n ω ∂(poissonProduct r n) = mu c := by
  intro r
  -- Step 1: Unfold T as a finite sum
  simp only [T]
  -- Step 2: Linearity of expectation (swap integral and sum)
  rw [integral_finset_sum Finset.univ (fun i _ => by
    exact integrable_comp_eval (μ := fun _ => poissonMeasure r) (poisson_quadFunc_integrable r))]
  -- Step 3: Each integral over the product equals the marginal integral
  simp_rw [show poissonProduct r n = Measure.pi (fun _ => poissonMeasure r) from rfl]
  simp_rw [integral_comp_eval (μ := fun _ => poissonMeasure r)
    (poisson_quadFunc_integrable r).aestronglyMeasurable]
  -- Step 4: Apply the Poisson factorial moment E[X(X-1)] = λ²
  simp_rw [poisson_factorial_moment_2 r]
  -- Step 5: Sum of n copies of r² = n * r²
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 6: Algebraic simplification n * (c/√n)² = c²
  unfold mu
  change (n : ℝ) * (r : ℝ) ^ 2 = c ^ 2
  have hr : (r : ℝ) = c / Real.sqrt n := by
    simp [r, lambdaNNReal]
  rw [hr]
  exact mean_simplify c n hn

-- ============================================================
-- Variance of T_n: helper lemmas
-- ============================================================

/-- `quadFunc` is measurable (on the discrete σ-algebra). -/
private theorem measurable_quadFunc : Measurable (quadFunc : ℕ → ℝ) :=
  measurable_from_top

/-- The coordinate projections composed with `quadFunc` are independent
    under the product Poisson measure. -/
private theorem iIndepFun_quadFunc_coords (r : ℝ≥0) (n : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℕ) => quadFunc (ω i))
      (poissonProduct r n) := by
  have hid : ∀ i : Fin n, AEMeasurable (fun (x : ℕ) => x) (poissonMeasure r) :=
    fun _ => measurable_id.aemeasurable
  exact (iIndepFun_pi (μ := fun _ => poissonMeasure r) hid).comp
    (fun _ => quadFunc) (fun _ => measurable_quadFunc)

/-- Each coordinate `quadFunc ∘ eval i` is in L² under the product measure. -/
private theorem memLp_quadFunc_coord (r : ℝ≥0) (n : ℕ) (i : Fin n) :
    MemLp (fun ω : Fin n → ℕ => quadFunc (ω i)) 2 (poissonProduct r n) := by
  refine (poisson_quadFunc_memLp r).comp_measurable measurable_pi_apply
  norm_num

/-- The variance of `quadFunc ∘ eval i` over the product measure equals the marginal
    variance of `quadFunc` over the Poisson measure.

    This is the key lemma connecting the product-space variance to the single-coordinate
    variance. It holds because `Measure.pi` projects to its marginals. -/
private theorem variance_quadFunc_coord (r : ℝ≥0) (n : ℕ) (i : Fin n) :
    variance (fun ω : Fin n → ℕ => quadFunc (ω i)) (poissonProduct r n) =
      variance (fun x : ℕ => quadFunc x) (poissonMeasure r) := by
  exact (measurePreserving_eval (fun _ => poissonMeasure r) i).variance_fun_comp
    measurable_quadFunc.aemeasurable

-- ============================================================
-- Variance of T_n
-- ============================================================

/-- **Variance of T_n**: Var(T_n) = 2c² + 4c³/√n (uniform in n ≥ 1).

    By independence: Var(T_n) = n · Var(X₁(X₁-1)) = n · (4λ³ + 2λ²).
    Then `variance_simplify` gives 2c² + 4c³/√n. -/
theorem variance_Tn (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 0 < n) :
    let r := lambdaNNReal c hc n
    variance (fun ω : Fin n → ℕ => T n ω) (poissonProduct r n) = sigmaSq c n := by
  intro r
  -- Step 1: Rewrite T as a Finset.univ sum
  have hT : (fun ω : Fin n → ℕ => T n ω) =
      (∑ i ∈ Finset.univ, (fun j (ω : Fin n → ℕ) => quadFunc (ω j)) i) := by
    ext ω; simp [T, Finset.sum_apply]
  rw [hT]
  -- Step 2: Apply IndepFun.variance_sum using pairwise independence
  rw [IndepFun.variance_sum
    (fun i _ => memLp_quadFunc_coord r n i)
    (fun i _ j _ hij => (iIndepFun_quadFunc_coords r n).indepFun hij)]
  -- Step 3: Each variance equals the marginal variance
  simp_rw [variance_quadFunc_coord r n]
  -- Step 4: Apply poisson_quadFunc_variance
  simp_rw [poisson_quadFunc_variance r]
  -- Step 5: Sum of n copies
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 6: Algebraic simplification
  unfold sigmaSq
  have hr : (r : ℝ) = c / Real.sqrt n := by simp [r, lambdaNNReal]
  rw [hr]
  exact variance_simplify c n hn

-- ============================================================
-- Useful bounds on σ_n
-- ============================================================

/-- σ²_n ≥ 2c² > 0 when c > 0, uniformly in n. -/
theorem sigmaSq_pos (c : ℝ) (hc : 0 < c) (n : ℕ) : 0 < sigmaSq c n := by
  unfold sigmaSq
  have h1 : 0 < 2 * c ^ 2 := by positivity
  have h2 : 0 ≤ 4 * c ^ 3 / Real.sqrt n := by positivity
  linarith

/-- σ²_n is bounded above: σ²_n ≤ 2c² + 4c³ (uniform in n ≥ 1). -/
theorem sigmaSq_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 1 ≤ n) :
    sigmaSq c n ≤ 2 * c ^ 2 + 4 * c ^ 3 := by
  unfold sigmaSq
  have h1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hc3 : 0 ≤ 4 * c ^ 3 := by positivity
  have h2 : 4 * c ^ 3 / Real.sqrt (n : ℝ) ≤ 4 * c ^ 3 := by
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos h1)]
    nlinarith
  linarith

/-- σ²_n ≥ 2c² when c ≥ 0 (uniform in n). -/
theorem sigmaSq_ge (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    2 * c ^ 2 ≤ sigmaSq c n := by
  unfold sigmaSq
  have : 0 ≤ 4 * c ^ 3 / Real.sqrt (n : ℝ) := by
    apply div_nonneg _ (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg c]
  linarith

end TailBounds
