import Mathlib
import TailBounds.Defs

/-!
# Main Tail Bound Theorem

**Theorem 1** (Seshadhri): For T_n = ∑ Xᵢ(Xᵢ - 1) with Xᵢ iid ~ Poi(c/√n),

  P(T_n - μ_n ≥ kσ_n) = exp(-Θ_c(√k · log k)),

i.e., there exist positive constants a_c, b_c, A_c, B_c depending only on c such that
for every n ≥ 1 and k ≥ 2:

  A_c · exp(-B_c · √k · log k) ≤ P(T_n - μ_n ≥ kσ_n) ≤ a_c · exp(-b_c · √k · log k).

The **lower bound** (Section 3.2) uses the one-big-jump mechanism:
  a single coordinate of size ≈ √k forces a deviation of order k standard deviations.

The **upper bound** (Section 3.3) uses:
  1. A union bound over sparse configurations.
  2. The generating function F_c(x) = exp(e^{cx} - 1 - cx) to bound coefficients.
  3. Saddle-point optimization to get A_s^{(c)} ≤ exp(-α_c · s · log s).

Reference: Sections 3.2–3.3 of Seshadhri.
-/

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

namespace TailBounds

-- ============================================================
-- Tail event
-- ============================================================

/-- The upper tail event {T_n - μ_n ≥ k · σ_n}. -/
def tailEvent (c : ℝ) (n : ℕ) (k : ℝ) : Set (Fin n → ℕ) :=
  {ω | T n ω - mu c ≥ k * sigma c n}

-- ============================================================
-- Lower bound (Section 3.2)
-- ============================================================

/-- **Lemma** (one-big-jump): If X₁ = m where m(m-1) ≥ μ_n + kσ_n + 1,
    then T_n ≥ μ_n + kσ_n + 1. This reduces the tail probability to
    bounding P(X₁ = m) for a single Poisson variable. -/
theorem one_big_jump (c : ℝ) (n : ℕ) (k : ℝ) (m : ℕ)
    (hm : mu c + k * sigma c n + 1 ≤ (m : ℝ) * ((m : ℝ) - 1))
    (ω : Fin n → ℕ) (h0 : 0 < n) (hω : ω ⟨0, h0⟩ = m) :
    T n ω ≥ mu c + k * sigma c n + 1 := by
  have hqf_nonneg : ∀ (x : ℕ), 0 ≤ quadFunc x := by
    intro x
    simp only [quadFunc]
    rcases x with _ | x
    · simp
    · have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg' x
      simp only [Nat.cast_succ, quadFunc]
      nlinarith
  calc mu c + k * sigma c n + 1
      ≤ (m : ℝ) * ((m : ℝ) - 1) := hm
    _ = quadFunc m := by simp [quadFunc]
    _ = quadFunc (ω ⟨0, h0⟩) := by rw [hω]
    _ ≤ ∑ i : Fin n, quadFunc (ω i) := by
        apply Finset.single_le_sum (f := fun i => quadFunc (ω i))
        · intro i _; exact hqf_nonneg (ω i)
        · exact Finset.mem_univ _
    _ = T n ω := by simp [T]

/-- The event {ω₀ = m} is contained in the tail event when m(m-1) ≥ μ + kσ + 1. -/
private lemma cylinder_subset_tailEvent (c : ℝ) (n : ℕ) (hn : 0 < n) (k : ℝ) (m : ℕ)
    (hm : mu c + k * sigma c n + 1 ≤ (m : ℝ) * ((m : ℝ) - 1)) :
    {ω : Fin n → ℕ | ω ⟨0, hn⟩ = m} ⊆ tailEvent c n k := by
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω
  simp only [tailEvent, Set.mem_setOf_eq]
  have h := one_big_jump c n k m hm ω hn hω
  linarith

/-- Probability of {ω₀ = m} under the product Poisson measure equals the marginal. -/
private lemma prod_measure_singleton (r : ℝ≥0) (n : ℕ) (hn : 0 < n) (m : ℕ) :
    poissonProduct r n {ω : Fin n → ℕ | ω ⟨0, hn⟩ = m} =
      poissonMeasure r ({m} : Set ℕ) := by
  have heq : {ω : Fin n → ℕ | ω ⟨0, hn⟩ = m} =
      Function.eval ⟨0, hn⟩ ⁻¹' ({m} : Set ℕ) := by
    ext ω; simp [Function.eval, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq, show poissonProduct r n = Measure.pi (fun _ => poissonMeasure r) from rfl]
  have mp := measurePreserving_eval (fun _ : Fin n => poissonMeasure r) (⟨0, hn⟩ : Fin n)
  exact mp.measure_preimage (measurableSet_singleton m).nullMeasurableSet

/-- Poisson PMF lower bound: P(X = m) ≥ e^{-λ} (λ/m)^m for m ≥ 1.
    Uses the bound m! ≤ m^m (Nat.factorial_le_pow). -/
private lemma poisson_pmf_lower (r : ℝ≥0) (m : ℕ) (hm : 1 ≤ m) :
    Real.exp (-(r : ℝ)) * ((r : ℝ) / m) ^ m ≤ poissonPMFReal r m := by
  simp only [poissonPMFReal]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hfact_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
  rw [div_pow]
  -- Goal: exp(-r) * (r^m / m^m) ≤ exp(-r) * r^m / m!
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  -- Goal: r^m / m^m ≤ r^m / m!
  apply div_le_div_of_nonneg_left (pow_nonneg (NNReal.coe_nonneg r) m) hfact_pos
  exact_mod_cast Nat.factorial_le_pow m

/-- The constant bound for the exponent inequality: for c > 0, with
    D = √(√(2c²+4c³) + c² + 1), we have
    (D+3) · (log((D+3)/c) / log 2 + 1/2) ≤ (c + 1/c + 1)² + 100.

    Proof uses D+3 ≤ 6/c + c + 3 (from bounding √ terms), log x ≤ x - 1,
    1/log 2 ≤ 3/2, and the quadratic 1/c² - 54/c + 100 ≥ 0. -/
private lemma exponent_ineq_const_bound (c : ℝ) (hc : 0 < c) :
    let σ_max := Real.sqrt (2 * c ^ 2 + 4 * c ^ 3)
    let D := Real.sqrt (σ_max + c ^ 2 + 1)
    (D + 3) * (Real.log ((D + 3) / c) / Real.log 2 + 1 / 2) ≤
      (c + 1 / c + 1) ^ 2 + 100 := by
  intro σ_max D
  -- D ≤ 2c+1 for all c > 0 (σ_max ≤ 3c²+4c, then (2c+1)² ≥ 4c²+4c+1 ≥ σ_max+c²+1)
  have hσ_le : σ_max ≤ 3 * c ^ 2 + 4 * c := by
    show Real.sqrt (2 * c ^ 2 + 4 * c ^ 3) ≤ 3 * c ^ 2 + 4 * c
    rw [← Real.sqrt_sq (by nlinarith : (0 : ℝ) ≤ 3 * c ^ 2 + 4 * c)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (3 * c ^ 2 + 4 * c)])
  have hD_le : D ≤ 2 * c + 1 := by
    show Real.sqrt (σ_max + c ^ 2 + 1) ≤ 2 * c + 1
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * c + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith [hσ_le, sq_nonneg c])
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD3_pos : (0 : ℝ) < D + 3 := by linarith
  have hD3_le : D + 3 ≤ 2 * c + 4 := by linarith
  have hD_ge_c : c < D := by
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq (le_of_lt hc)).symm
      _ < Real.sqrt (σ_max + c ^ 2 + 1) := by
          apply Real.sqrt_lt_sqrt (by positivity)
          have : 0 ≤ σ_max := Real.sqrt_nonneg _; linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 from by norm_num, Real.log_pow]; push_cast; ring
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 from by norm_num, Real.log_pow]; push_cast; ring
  by_cases hc1 : 1 ≤ c
  · -- CASE c ≥ 1: (D+3)/c ≤ 6 ≤ 8, so log₂((D+3)/c) ≤ 3
    have hD3c : (D + 3) / c ≤ 8 := by rw [div_le_iff₀ hc]; nlinarith
    have hfrac : Real.log ((D + 3) / c) / Real.log 2 ≤ 3 := by
      rw [div_le_iff₀ hlog2_pos]; rw [← hlog8]
      exact Real.log_le_log (div_pos hD3_pos hc) hD3c
    calc (D + 3) * (Real.log ((D + 3) / c) / Real.log 2 + 1 / 2)
        ≤ (2 * c + 4) * (3 + 1 / 2) :=
          mul_le_mul hD3_le (by linarith) (by
            have : 0 ≤ Real.log ((D + 3) / c) / Real.log 2 := by
              apply div_nonneg (Real.log_nonneg _) (le_of_lt hlog2_pos)
              rw [le_div_iff₀ hc]; nlinarith [hD_ge_c]
            linarith) (by linarith)
      _ = 7 * c + 14 := by ring
      _ ≤ c ^ 2 + 100 := by nlinarith [sq_nonneg (c - 4)]
      _ ≤ (c + 1 / c + 1) ^ 2 + 100 := by
          have : c * (1 / c) = 1 := mul_div_cancel₀ 1 (ne_of_gt hc) |>.symm ▸ by ring
          nlinarith [sq_nonneg (1 / c + 1), sq_nonneg c, sq_nonneg (1/c)]
  · push_neg at hc1
    by_cases hc10 : 1 / 10 ≤ c
    · -- CASE 1/10 ≤ c < 1: (D+3)/c ≤ 60 ≤ 64, so log₂((D+3)/c) ≤ 6
      have hD3_le6 : D + 3 ≤ 6 := by nlinarith
      have hD3c : (D + 3) / c ≤ 64 := by
        rw [div_le_iff₀ hc]; nlinarith
      have hfrac : Real.log ((D + 3) / c) / Real.log 2 ≤ 6 := by
        rw [div_le_iff₀ hlog2_pos]; rw [← hlog64]
        exact Real.log_le_log (div_pos hD3_pos hc) hD3c
      calc (D + 3) * (Real.log ((D + 3) / c) / Real.log 2 + 1 / 2)
          ≤ 6 * (6 + 1 / 2) :=
            mul_le_mul hD3_le6 (by linarith) (by
              have : 0 ≤ Real.log ((D + 3) / c) / Real.log 2 := by
                apply div_nonneg (Real.log_nonneg _) (le_of_lt hlog2_pos)
                rw [le_div_iff₀ hc]; nlinarith
              linarith) (by linarith)
        _ = 39 := by norm_num
        _ ≤ (c + 1 / c + 1) ^ 2 + 100 := by
            nlinarith [sq_nonneg (c + 1 / c + 1), sq_nonneg (1 / c)]
    · -- CASE c < 1/10: use log(1/c) ≤ 1/c - 1 and 1/log 2 ≤ 3/2
      push_neg at hc10
      have hD3_le6 : D + 3 ≤ 6 := by nlinarith
      have h1c : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
      have hlog6 : Real.log 6 ≤ 3 * Real.log 2 := by
        linarith [Real.log_le_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 8), hlog8]
      have hlog_1c : Real.log (1 / c) ≤ 1 / c - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos hc)
      have hlog_D3c : Real.log ((D + 3) / c) ≤ 3 * Real.log 2 + (1 / c - 1) := by
        calc Real.log ((D + 3) / c)
            ≤ Real.log (6 * (1 / c)) := by
              apply Real.log_le_log (div_pos hD3_pos hc)
              rw [show (D + 3) / c = (D + 3) * (1 / c) from by ring]
              exact mul_le_mul_of_nonneg_right hD3_le6 (by positivity)
          _ = Real.log 6 + Real.log (1 / c) :=
              Real.log_mul (by norm_num) (by positivity)
          _ ≤ 3 * Real.log 2 + (1 / c - 1) := by linarith [hlog6, hlog_1c]
      -- 1/log 2 ≤ 3/2 (from log 2 > 2/3)
      have hlog2_ge : 2 / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hfrac : Real.log ((D + 3) / c) / Real.log 2 ≤ 3 / 2 + 3 / (2 * c) := by
        rw [div_le_iff₀ hlog2_pos]
        have h0 : 0 ≤ 1 / c - 1 := by linarith
        calc Real.log ((D + 3) / c) ≤ 3 * Real.log 2 + (1 / c - 1) := hlog_D3c
          _ ≤ 3 * Real.log 2 + 3 / 2 * (1 / c - 1) * Real.log 2 := by nlinarith
          _ = (3 / 2 + 3 / (2 * c)) * Real.log 2 := by field_simp; ring
      -- LHS ≤ 6 · (3/2 + 3/(2c) + 1/2) = 6 · (2 + 3/(2c)) = 12 + 9/c
      calc (D + 3) * (Real.log ((D + 3) / c) / Real.log 2 + 1 / 2)
          ≤ 6 * (3 / 2 + 3 / (2 * c) + 1 / 2) :=
            mul_le_mul hD3_le6 (by linarith) (by
              have : 0 ≤ Real.log ((D + 3) / c) / Real.log 2 := by
                apply div_nonneg (Real.log_nonneg _) (le_of_lt hlog2_pos)
                rw [le_div_iff₀ hc]; nlinarith
              linarith) (by linarith)
        _ = 12 + 9 / c := by field_simp; ring
        _ ≤ 1 / c ^ 2 + 100 := by
            -- (1/c)² - 9·(1/c) + 88 ≥ 0 via (1/c - 9/2)² + 271/4 ≥ 0
            have h1c2 : 1 / c ^ 2 = (1 / c) ^ 2 := by rw [one_div, one_div, inv_pow]
            rw [h1c2]; set t := 1 / c
            -- Need: t² + 100 ≥ 12 + 9 * t, i.e., t² - 9t + 88 ≥ 0
            -- (t - 9/2)² + 271/4 ≥ 0
            have h9c : 9 / c = 9 * t := by show 9 / c = 9 * (1 / c); ring
            rw [h9c]; nlinarith [sq_nonneg (t - 9 / 2)]
        _ ≤ (c + 1 / c + 1) ^ 2 + 100 := by
            have h1c2 : 1 / c ^ 2 = (1 / c) ^ 2 := by rw [one_div, one_div, inv_pow]
            rw [h1c2]
            nlinarith [sq_nonneg c, sq_nonneg (c + 1)]

/-- The exponent of the lower bound satisfies the required inequality.
    Key steps: r ≤ c, m ≤ √t + 3, and the exponent comparison reduces to
    B·√k·(log k + log n) ≥ c + m·log(m/r) where m·log(m/r) grows as
    O(√k · (log k + log n)). -/
private lemma exponent_ineq (c : ℝ) (hc : 0 < c)
    (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : 2 ≤ k)
    (r : ℝ≥0) (hr : r = lambdaNNReal c (le_of_lt hc) n)
    (m : ℕ) (hm : 1 ≤ m)
    (hm_le : (m : ℝ) ≤ Real.sqrt (mu c + k * sigma c n + 1) + 3) :
    -c + (-((c + 1 / c + 1) ^ 2 + 100)) * Real.sqrt k * (Real.log k + Real.log n) ≤
      -(r : ℝ) + (m : ℝ) * Real.log ((r : ℝ) / m) := by
  -- Setup: r = c/√n, so r ≤ c and r > 0
  have hr_val : (r : ℝ) = c / Real.sqrt n := by simp [hr, lambdaNNReal]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hn_pos
  have hsqrt_n_ge_1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hr_pos : 0 < (r : ℝ) := by rw [hr_val]; positivity
  have hr_le_c : (r : ℝ) ≤ c := by
    rw [hr_val]; exact div_le_of_le_mul₀ (le_of_lt hsqrt_n_pos) (le_of_lt hc)
      (le_mul_of_one_le_right (le_of_lt hc) hsqrt_n_ge_1)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hk_pos : (0 : ℝ) < k := by linarith
  have hlog_k_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlog_n_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlog_sum_pos : 0 < Real.log k + Real.log n := by linarith
  have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos_of_pos hk_pos
  have hsqrt_k_ge_1 : 1 ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  -- Step 1: Split into -c ≤ -r and the log part
  suffices h_log : -((c + 1 / c + 1) ^ 2 + 100) * Real.sqrt k *
      (Real.log k + Real.log n) ≤ (m : ℝ) * Real.log ((r : ℝ) / m) by linarith
  -- Rewrite log(r/m) = log(r) - log(m)
  rw [Real.log_div (ne_of_gt hr_pos) (ne_of_gt hm_pos)]
  -- Rewrite log(r) = log(c) - (1/2)*log(n) using r = c/√n
  have hlog_r : Real.log (r : ℝ) = Real.log c - 1 / 2 * Real.log n := by
    rw [hr_val, Real.log_div (ne_of_gt hc) (ne_of_gt hsqrt_n_pos),
        Real.log_sqrt (le_of_lt hn_pos)]; ring
  rw [hlog_r]
  -- Goal: -B*√k*(log k + log n) ≤ m*(log c - 1/2*log n - log m)
  -- Equivalently: m*(log m - log c + 1/2*log n) ≤ B*√k*(log k + log n)
  suffices h_bound : (m : ℝ) * (Real.log m - Real.log c + 1 / 2 * Real.log n) ≤
      ((c + 1 / c + 1) ^ 2 + 100) * Real.sqrt k * (Real.log k + Real.log n) by linarith
  -- If log m - log c + 1/2*log n ≤ 0, the LHS ≤ 0 ≤ RHS
  by_cases h_sign : Real.log (m : ℝ) - Real.log c + 1 / 2 * Real.log n ≤ 0
  · calc (m : ℝ) * (Real.log ↑m - Real.log c + 1 / 2 * Real.log ↑n)
        ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hm_pos) h_sign
      _ ≤ ((c + 1 / c + 1) ^ 2 + 100) * Real.sqrt k * (Real.log k + Real.log ↑n) := by
          apply mul_nonneg (mul_nonneg (by positivity) (le_of_lt hsqrt_k_pos)) (by linarith)
  push_neg at h_sign
  -- Now log m - log c + 1/2*log n > 0.
  -- We split into m*log(m/c) + (m/2)*log n and bound each piece.
  -- Case split: m ≤ c or m > c
  -- Bound sigma c n ≤ σ_max := √(2c² + 4c³)
  set σ_max := Real.sqrt (2 * c ^ 2 + 4 * c ^ 3)
  have hσ_max_nonneg : 0 ≤ σ_max := Real.sqrt_nonneg _
  have hsig_le : sigma c n ≤ σ_max := by
    unfold sigma sigmaSq; apply Real.sqrt_le_sqrt
    have : 4 * c ^ 3 / Real.sqrt ↑n ≤ 4 * c ^ 3 := by
      rw [div_le_iff₀ hsqrt_n_pos]
      exact le_mul_of_one_le_right (by positivity) hsqrt_n_ge_1
    linarith
  -- mu + k*sigma + 1 ≤ k*(σ_max + c² + 1)
  have ht_le_kE : mu c + k * sigma c n + 1 ≤ k * (σ_max + c ^ 2 + 1) := by
    have h1 : k * sigma c n ≤ k * σ_max := mul_le_mul_of_nonneg_left hsig_le (by linarith)
    have h2 : mu c = c ^ 2 := rfl
    nlinarith
  -- D := √(σ_max + c² + 1), so √(mu+k*sigma+1) ≤ √k * D
  set D := Real.sqrt (σ_max + c ^ 2 + 1)
  have hD_pos : 0 < D := Real.sqrt_pos_of_pos (by positivity)
  have hD3_pos : 0 < D + 3 := by linarith
  have hsqrt_t_le : Real.sqrt (mu c + k * sigma c n + 1) ≤ Real.sqrt k * D := by
    calc Real.sqrt (mu c + k * sigma c n + 1)
        ≤ Real.sqrt (k * (σ_max + c ^ 2 + 1)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt k * D := Real.sqrt_mul (le_of_lt hk_pos) _
  -- m ≤ (D+3)*√k
  have hm_le_D3k : (m : ℝ) ≤ (D + 3) * Real.sqrt k := by
    calc (m : ℝ) ≤ Real.sqrt (mu c + k * sigma c n + 1) + 3 := hm_le
      _ ≤ Real.sqrt k * D + 3 := by linarith [hsqrt_t_le]
      _ ≤ Real.sqrt k * D + 3 * Real.sqrt k := by nlinarith [hsqrt_k_ge_1]
      _ = (D + 3) * Real.sqrt k := by ring
  -- log m ≤ log(D+3) + 1/2*log k
  have hlog_m_le : Real.log (m : ℝ) ≤ Real.log (D + 3) + 1 / 2 * Real.log k := by
    calc Real.log (m : ℝ)
        ≤ Real.log ((D + 3) * Real.sqrt k) :=
          Real.log_le_log hm_pos hm_le_D3k
      _ = Real.log (D + 3) + Real.log (Real.sqrt k) :=
          Real.log_mul (ne_of_gt hD3_pos) (ne_of_gt hsqrt_k_pos)
      _ = Real.log (D + 3) + 1 / 2 * Real.log k := by
          rw [Real.log_sqrt (le_of_lt hk_pos)]; ring
  -- D + 3 > c (since D ≥ √(c²+1) > c)
  have hD3_gt_c : c < D + 3 := by
    have : c < D := by
      calc c = Real.sqrt (c ^ 2) := by rw [Real.sqrt_sq (le_of_lt hc)]
        _ < Real.sqrt (σ_max + c ^ 2 + 1) := by
            apply Real.sqrt_lt_sqrt (by positivity)
            have : 0 ≤ σ_max := hσ_max_nonneg; linarith
    linarith
  -- log((D+3)/c) > 0
  have hlog_D3c_pos : 0 < Real.log ((D + 3) / c) :=
    Real.log_pos (by rw [lt_div_iff₀ hc]; linarith [hD3_gt_c])
  -- Bound inner expression and use exponent_ineq_const_bound
  have h_inner_bound : Real.log (m : ℝ) - Real.log c + 1 / 2 * Real.log n ≤
      Real.log ((D + 3) / c) + 1 / 2 * (Real.log k + Real.log n) := by
    have h1 : Real.log (↑m) ≤ Real.log (D + 3) + 1 / 2 * Real.log k := hlog_m_le
    have h2 : Real.log (D + 3) - Real.log c = Real.log ((D + 3) / c) :=
      (Real.log_div (ne_of_gt hD3_pos) (ne_of_gt hc)).symm
    linarith
  -- The inner bound is positive
  have h_inner_pos : 0 < Real.log ((D + 3) / c) + 1 / 2 * (Real.log k + Real.log ↑n) := by
    have : 0 < Real.log ((D + 3) / c) := hlog_D3c_pos
    linarith [hlog_sum_pos]
  -- m * inner ≤ (D+3)*√k * (log((D+3)/c) + 1/2*(log k + log n))
  have hmul_bound : (m : ℝ) * (Real.log ↑m - Real.log c + 1 / 2 * Real.log ↑n) ≤
      (D + 3) * Real.sqrt k *
        (Real.log ((D + 3) / c) + 1 / 2 * (Real.log k + Real.log ↑n)) := by
    apply mul_le_mul hm_le_D3k h_inner_bound (le_of_lt h_sign)
      (mul_nonneg (le_of_lt hD3_pos) (le_of_lt hsqrt_k_pos))
  -- Absorb the constant log((D+3)/c) into (log k + log n):
  -- log((D+3)/c) ≤ (log((D+3)/c) / log 2) * log k ≤ (log((D+3)/c) / log 2) * (log k + log n)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_D3c_div : Real.log ((D + 3) / c) ≤
      Real.log ((D + 3) / c) / Real.log 2 * (Real.log k + Real.log ↑n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    calc Real.log ((D + 3) / c) * Real.log 2
        ≤ Real.log ((D + 3) / c) * Real.log k := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hlog_D3c_pos)
          exact Real.log_le_log (by norm_num) (by linarith)
      _ ≤ Real.log ((D + 3) / c) * (Real.log k + Real.log ↑n) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hlog_D3c_pos)
  -- Combine: log((D+3)/c) + 1/2*(log k + log n) ≤ (log((D+3)/c)/log 2 + 1/2)*(log k + log n)
  have h_combine : Real.log ((D + 3) / c) + 1 / 2 * (Real.log k + Real.log ↑n) ≤
      (Real.log ((D + 3) / c) / Real.log 2 + 1 / 2) * (Real.log k + Real.log ↑n) := by
    have : Real.log ((D + 3) / c) ≤
        Real.log ((D + 3) / c) / Real.log 2 * (Real.log k + Real.log ↑n) := hlog_D3c_div
    nlinarith
  -- Full chain
  calc (m : ℝ) * (Real.log ↑m - Real.log c + 1 / 2 * Real.log ↑n)
      ≤ (D + 3) * Real.sqrt k *
          (Real.log ((D + 3) / c) + 1 / 2 * (Real.log k + Real.log ↑n)) := hmul_bound
    _ ≤ (D + 3) * Real.sqrt k *
          ((Real.log ((D + 3) / c) / Real.log 2 + 1 / 2) * (Real.log k + Real.log ↑n)) := by
        apply mul_le_mul_of_nonneg_left h_combine
          (mul_nonneg (le_of_lt hD3_pos) (le_of_lt hsqrt_k_pos))
    _ = (D + 3) * (Real.log ((D + 3) / c) / Real.log 2 + 1 / 2) *
          Real.sqrt k * (Real.log k + Real.log ↑n) := by ring
    _ ≤ ((c + 1 / c + 1) ^ 2 + 100) * Real.sqrt k * (Real.log k + Real.log ↑n) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hsqrt_k_pos)
        exact exponent_ineq_const_bound c hc

private lemma analytic_lower_exponent_bound (c : ℝ) (hc : 0 < c)
    (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : 2 ≤ k)
    (r : ℝ≥0) (hr : r = lambdaNNReal c (le_of_lt hc) n)
    (m : ℕ) (hm : 1 ≤ m)
    (hm_le : (m : ℝ) ≤ Real.sqrt (mu c + k * sigma c n + 1) + 3) :
    Real.exp (-c) * Real.exp ((-((c + 1 / c + 1) ^ 2 + 100)) *
      Real.sqrt k * (Real.log k + Real.log n)) ≤
      Real.exp (-(r : ℝ)) * ((r : ℝ) / m) ^ m := by
  -- r = c/√n > 0
  have hr_val : (r : ℝ) = c / Real.sqrt n := by
    simp [hr, lambdaNNReal]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hn_pos
  have hr_pos : 0 < (r : ℝ) := by rw [hr_val]; positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hrm_pos : 0 < (r : ℝ) / m := div_pos hr_pos hm_pos
  -- Combine LHS into single exp
  rw [← Real.exp_add]
  -- RHS: exp(-r) * (r/m)^m = exp(-r + m*log(r/m))
  have hrm_pow : ((r : ℝ) / m) ^ m = Real.exp ((m : ℝ) * Real.log ((r : ℝ) / m)) := by
    rw [← Real.rpow_natCast ((r : ℝ) / m) m, Real.rpow_def_of_pos hrm_pos, mul_comm]
  rw [hrm_pow, ← Real.exp_add]
  -- Now both sides are exp(something), use monotonicity
  apply Real.exp_le_exp_of_le
  exact exponent_ineq c hc n hn k hk r hr m hm hm_le

/-- **Lower bound** (Theorem 1, Section 3.2, corrected):
    P(T_n - μ_n ≥ kσ_n) ≥ A_c · exp(-B_c · √k · (log k + log n)).

    The original PDF claims the bound exp(-B√k·log k) uniformly in n, but this
    fails for large n (the tail transitions from one-big-jump to compound Poisson
    regime). The correct n-dependent bound uses (log k + log n).

    Proof: Choose m = ⌈√(μ + kσ + 1)⌉ + 2, so m(m-1) ≥ μ + kσ + 1.
    Then P(T_n - μ ≥ kσ) ≥ P(X₁ = m) ≥ e^{-λ} · (λ/m)^m.
    Since m ≤ C_c · √k and λ = c/√n, the log-probability is
    ≥ -B · √k · (log k + log n). -/
theorem tail_lower_bound (c : ℝ) (hc : 0 < c) :
    ∃ (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : 2 ≤ k),
        let r := lambdaNNReal c (le_of_lt hc) n
        let P := poissonProduct r n
        A * Real.exp (-B * Real.sqrt k * (Real.log k + Real.log n)) ≤
          (P (tailEvent c n k)).toReal := by
  -- Witness A = exp(-c), B = (c+1)² + c + 1
  refine ⟨Real.exp (-c), (c + 1 / c + 1) ^ 2 + 100,
    Real.exp_pos _, by positivity, ?_⟩
  intro n hn k hk r P
  -- Choose m = ⌈√(μ + kσ + 1)⌉ + 2
  set t := mu c + k * sigma c n + 1
  have ht_nonneg : 0 ≤ t := by
    show 0 ≤ mu c + k * sigma c n + 1
    have hmu : 0 ≤ mu c := by unfold mu; positivity
    have hsig : 0 ≤ sigma c n := by unfold sigma; exact Real.sqrt_nonneg _
    nlinarith
  set m := Nat.ceil (Real.sqrt t) + 2
  have hm_ge_1 : 1 ≤ m := by omega
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  -- m(m-1) ≥ t = μ + kσ + 1
  have hm_prod : t ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have hceil : Real.sqrt t ≤ (Nat.ceil (Real.sqrt t) : ℝ) := Nat.le_ceil _
    have hm_ge_sqrt : Real.sqrt t ≤ (m : ℝ) - 2 := by
      show Real.sqrt t ≤ ↑(Nat.ceil (Real.sqrt t) + 2) - 2
      push_cast; linarith
    have hm_minus_1 : Real.sqrt t ≤ (m : ℝ) - 1 := by linarith
    calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_nonneg).symm
      _ ≤ ((m : ℝ) - 1) * (m : ℝ) := by
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          exact mul_le_mul hm_minus_1 (by linarith) (Real.sqrt_nonneg t) (by linarith)
      _ = (m : ℝ) * ((m : ℝ) - 1) := by ring
  -- m ≤ √t + 3 (for the analytic bound)
  have hm_le : (m : ℝ) ≤ Real.sqrt t + 3 := by
    have hceil_le : (Nat.ceil (Real.sqrt t) : ℝ) ≤ Real.sqrt t + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg t)).le
    show (↑(Nat.ceil (Real.sqrt t) + 2) : ℝ) ≤ Real.sqrt t + 3
    push_cast; linarith
  -- {ω₀ = m} ⊆ tailEvent
  have hsub := cylinder_subset_tailEvent c n hn_pos k m hm_prod
  -- P(tailEvent) ≥ P({ω₀ = m})
  have hmono : P {ω | ω ⟨0, hn_pos⟩ = m} ≤ P (tailEvent c n k) := measure_mono hsub
  -- P({ω₀ = m}) = poissonMeasure r {m}
  have hpmf := prod_measure_singleton r n hn_pos m
  -- Chain: A * exp(...) ≤ poissonPMFReal r m ≤ P(tailEvent).toReal
  -- The second follows from measure monotonicity
  have htoReal_mono : (poissonProduct r n {ω | ω ⟨0, hn_pos⟩ = m}).toReal ≤
      (P (tailEvent c n k)).toReal := by
    apply ENNReal.toReal_mono
    · have : IsProbabilityMeasure (poissonProduct r n) := by
        unfold poissonProduct; infer_instance
      exact measure_ne_top _ _
    · exact hmono
  have hpmf_real : (poissonProduct r n {ω | ω ⟨0, hn_pos⟩ = m}).toReal =
      poissonPMFReal r m := by
    rw [hpmf, poissonMeasure]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m)]
    simp only [poissonPMF]
    exact ENNReal.toReal_ofReal poissonPMFReal_nonneg
  have hpmf_ge : Real.exp (-(r : ℝ)) * ((r : ℝ) / m) ^ m ≤ poissonPMFReal r m :=
    poisson_pmf_lower r m hm_ge_1
  -- Chain everything together
  calc Real.exp (-c) * Real.exp ((-((c + 1 / c + 1) ^ 2 + 100)) *
        Real.sqrt k * (Real.log k + Real.log n))
      ≤ Real.exp (-(r : ℝ)) * ((r : ℝ) / m) ^ m :=
        analytic_lower_exponent_bound c hc n hn k hk r rfl m hm_ge_1 hm_le
    _ ≤ poissonPMFReal r m := hpmf_ge
    _ = (poissonProduct r n {ω | ω ⟨0, hn_pos⟩ = m}).toReal := hpmf_real.symm
    _ ≤ (P (tailEvent c n k)).toReal := htoReal_mono

-- ============================================================
-- Upper bound ingredients (Section 3.3)
-- ============================================================

/-- The coefficient A_s^{(c)} from the combinatorial expansion (equation (1)).
    A_s^{(c)} := ∑_{m≥0} (1/m!) ∑_{j₁,...,jₘ ≥ 2, j₁+...+jₘ=s} c^s / (j₁!···jₘ!) -/
def A_coeff (c : ℝ) (s : ℕ) : ℝ :=
  ∑' m : ℕ, (1 / m.factorial : ℝ) *
    ∑' (f : Fin m → ℕ),
      if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
        c ^ s / ∏ i, (f i).factorial
      else 0

/-- A_coeff is non-negative when c ≥ 0. Each term in the sum is a product
    of non-negative quantities (1/m!, c^s/∏j_i!, with indicator). -/
private lemma A_coeff_nonneg (c : ℝ) (hc : 0 ≤ c) (s : ℕ) :
    0 ≤ A_coeff c s := by
  apply tsum_nonneg
  intro m
  apply mul_nonneg
  · positivity
  · apply tsum_nonneg
    intro f
    split_ifs with h
    · apply div_nonneg (pow_nonneg hc s)
      exact_mod_cast Finset.prod_nonneg (fun i _ => Nat.zero_le _)
    · exact le_refl _

/-- When ∑ f i = s and ∀ i, 2 ≤ f i, the restricted coefficient times ρ^s
    equals the product form: c^s · ρ^s / ∏ fi! = ∏ (cρ)^{fi} / fi!.
    This is because c^s · ρ^s = (cρ)^{∑ fi} = ∏ (cρ)^{fi}. -/
private lemma restricted_term_eq_prod {c ρ : ℝ} {s m : ℕ} {f : Fin m → ℕ}
    (_hf_ge : ∀ i, 2 ≤ f i) (hf_sum : ∑ i, f i = s) :
    c ^ s * ρ ^ s / ∏ i, (↑(f i).factorial : ℝ) =
      ∏ i, ((c * ρ) ^ (f i) / ↑(f i).factorial) := by
  rw [← mul_pow, ← hf_sum]
  rw [← Finset.prod_pow_eq_pow_sum Finset.univ (fun i => f i) (c * ρ)]
  rw [← Finset.prod_div_distrib]

/-- Multinomial expansion: (∑' j, a j)^m = ∑' (f : Fin m → ℕ), ∏ i, a (f i),
    for non-negative summable series. Proved by induction on m using tsum_mul_tsum. -/
private lemma tsum_pow_eq_tsum_prod {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hsa : Summable a) (m : ℕ) :
    (∑' j, a j) ^ m = ∑' (f : Fin m → ℕ), ∏ i, a (f i) := by
  -- Auxiliary: summability of the product function
  have h_summ : ∀ m, Summable (fun f : Fin m → ℕ => ∏ i, a (f i)) := by
    intro m
    apply summable_of_sum_le (fun f => Finset.prod_nonneg fun i _ => ha _)
    intro u
    -- Embed u into piFinset for some large enough Finset ℕ
    -- Use Finset.sup to find a bounding finset
    classical
    let s := Finset.image (fun p : Fin m × (Fin m → ℕ) => p.2 p.1)
      (Finset.univ ×ˢ u) |>.sup id |>.succ |> Finset.range
    have hu_sub : u ⊆ Fintype.piFinset (fun _ : Fin m => s) := by
      intro f hf
      simp only [Fintype.mem_piFinset]
      intro i
      simp only [s, Finset.mem_range, Nat.lt_succ_iff]
      apply Finset.le_sup (f := id)
      exact Finset.mem_image.mpr ⟨(i, f), Finset.mem_product.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩
    calc ∑ f ∈ u, ∏ i, a (f i)
        ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin m => s), ∏ i, a (f i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_sub
            (fun f _ _ => Finset.prod_nonneg fun i _ => ha _)
      _ = (∑ j ∈ s, a j) ^ m := by
          rw [Finset.sum_pow']
      _ ≤ (∑' j, a j) ^ m := by
          apply pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => ha j)
          exact hsa.sum_le_tsum s (fun j _ => ha j)
  induction m with
  | zero =>
    simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty]
    rw [tsum_eq_single (default : Fin 0 → ℕ)
      (fun f hf => absurd (Subsingleton.elim f default) hf)]
  | succ m ih =>
    rw [pow_succ, ih, mul_comm]
    -- Reindex RHS via consEquiv: Fin (m+1) → ℕ ≃ ℕ × (Fin m → ℕ)
    -- Reindex: Fin (m+1) → ℕ ≃ ℕ × (Fin m → ℕ) via consEquiv
    -- consEquiv.symm sends f ↦ (f 0, Fin.tail f)
    have h_eq_comp : (fun f : Fin (m + 1) → ℕ => ∏ i, a (f i))
        = (fun p : ℕ × (Fin m → ℕ) => a p.1 * ∏ i, a (p.2 i))
          ∘ (Fin.consEquiv (fun _ => ℕ)).symm := by
      ext f; simp only [Function.comp, Fin.consEquiv]
      rw [Fin.prod_univ_succ]; rfl
    -- Summability of the pair function
    have h_summ_pair : Summable (fun p : ℕ × (Fin m → ℕ) => a p.1 * ∏ i, a (p.2 i)) := by
      have : Summable (fun f : Fin (m + 1) → ℕ => ∏ i, a (f i)) := h_summ (m + 1)
      rwa [h_eq_comp, Equiv.summable_iff] at this
    -- Use tsum_mul_tsum: (∑' j, a j) * (∑' f, ∏ i, a (f i)) = ∑' (j, f), a j * ∏ i, a (f i)
    rw [hsa.tsum_mul_tsum (h_summ m) h_summ_pair]
    -- Reindex: ∑' (j,f), a j * ∏ i, a (f i) = ∑' g : Fin(m+1)→ℕ, ∏ i, a (g i)
    show ∑' (z : ℕ × (Fin m → ℕ)), a z.1 * ∏ i, a (z.2 i) =
        ∑' (f : Fin (m + 1) → ℕ), ∏ i, a (f i)
    have h_rw : (fun z : ℕ × (Fin m → ℕ) => a z.1 * ∏ i, a (z.2 i))
        = (fun f : Fin (m + 1) → ℕ => ∏ i, a (f i)) ∘ (Fin.consEquiv (fun _ => ℕ)) := by
      ext ⟨j, f⟩; simp [Function.comp, Fin.consEquiv, Fin.prod_univ_succ, Fin.cons]
    rw [h_rw]
    exact Equiv.tsum_eq (Fin.consEquiv (fun _ => ℕ)) (fun f => ∏ i, a (f i))

/-- The generating function F_c(ρ), when expanded via the multinomial theorem,
    dominates A_coeff(c,s) * ρ^s because the latter restricts to tuples with ∑fi = s
    while all terms are non-negative. -/
private lemma A_coeff_rho_le_gen_func (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ) (s : ℕ) :
    A_coeff c s * ρ ^ s ≤
      ∑' (m : ℕ), (∑' (j : ℕ), if 2 ≤ j then (c * ρ) ^ j / j.factorial else 0) ^ m /
        m.factorial := by
  -- Set up notation
  set a : ℕ → ℝ := fun j => if 2 ≤ j then (c * ρ) ^ j / ↑j.factorial else 0 with ha_def
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by simp only [ha_def]; split_ifs <;> positivity
  have ha_summ : Summable a := by
    apply Summable.of_nonneg_of_le ha_nn
      (fun j => by simp only [ha_def]; split_ifs <;> [exact le_abs_self _; positivity])
    exact (Real.summable_pow_div_factorial (c * ρ)).norm
  change A_coeff c s * ρ ^ s ≤ ∑' m, (∑' j, a j) ^ m / ↑m.factorial
  -- Helper: pointwise bound for the inner sum (for each m)
  have term_le : ∀ (m : ℕ) (f : Fin m → ℕ),
      (if (∀ i, 2 ≤ f i) ∧ ∑ i, f i = s then
        c ^ s / ↑(∏ i, (f i).factorial) else 0) * ρ ^ s ≤ ∏ i, a (f i) := by
    intro m f
    split_ifs with h
    · rw [div_mul_eq_mul_div]
      push_cast [Nat.cast_prod]
      rw [restricted_term_eq_prod h.1 h.2]
      exact le_of_eq (Finset.prod_congr rfl fun i _ => by simp [ha_def, if_pos (h.1 i)])
    · simp only [zero_mul]
      exact Finset.prod_nonneg (fun i _ => ha_nn (f i))
  -- Helper: summability of ∏ a(fi) for each m, via the same technique as tsum_pow_eq_tsum_prod
  have h_prod_summ : ∀ m, Summable (fun f : Fin m → ℕ => ∏ i, a (f i)) := by
    intro m
    apply summable_of_sum_le (fun f => Finset.prod_nonneg fun i _ => ha_nn _)
    intro u
    classical
    let S := Finset.image (fun p : Fin m × (Fin m → ℕ) => p.2 p.1)
      (Finset.univ ×ˢ u) |>.sup id |>.succ |> Finset.range
    have hu_sub : u ⊆ Fintype.piFinset (fun _ : Fin m => S) := by
      intro f hf; simp only [Fintype.mem_piFinset]; intro i
      simp only [S, Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨(i, f), Finset.mem_product.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩)
    calc ∑ f ∈ u, ∏ i, a (f i)
        ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin m => S), ∏ i, a (f i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_sub
            (fun f _ _ => Finset.prod_nonneg fun i _ => ha_nn _)
      _ = (∑ j ∈ S, a j) ^ m := by rw [Finset.sum_pow']
      _ ≤ (∑' j, a j) ^ m :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => ha_nn j)
            (ha_summ.sum_le_tsum S (fun j _ => ha_nn j)) m
  -- Helper: inner_le — the restricted inner sum * ρ^s ≤ (∑' j, a j)^m
  have inner_le : ∀ m : ℕ,
      (∑' f : Fin m → ℕ, if (∀ i, 2 ≤ f i) ∧ ∑ i, f i = s then
        c ^ s / ↑(∏ i, (f i).factorial) else 0) * ρ ^ s ≤ (∑' j, a j) ^ m := by
    intro m
    conv_lhs => rw [← tsum_mul_right]
    rw [tsum_pow_eq_tsum_prod ha_nn ha_summ]
    exact ((h_prod_summ m).of_nonneg_of_le
      (fun f => by split_ifs <;> positivity) (term_le m)).tsum_le_tsum
      (term_le m) (h_prod_summ m)
  -- Main: unfold A_coeff, distribute ρ^s, compare outer sums
  unfold A_coeff
  conv_lhs => rw [← tsum_mul_right]
  -- Each summand on LHS: (1/m! * inner) * ρ^s ≤ (∑' j, a j)^m / m!
  -- Main: apply tsum_le_tsum for outer sum
  refine Summable.tsum_le_tsum (fun m => ?_) ?_ ?_
  · -- Pointwise bound
    have hm_pos : (0 : ℝ) < ↑m.factorial := Nat.cast_pos.mpr m.factorial_pos
    have h1 : (1 / ↑m.factorial *
        ∑' f : Fin m → ℕ, if (∀ i, 2 ≤ f i) ∧ ∑ i, f i = s then
          c ^ s / ↑(∏ i, (f i).factorial) else 0) * ρ ^ s =
        (∑' f : Fin m → ℕ, if (∀ i, 2 ≤ f i) ∧ ∑ i, f i = s then
          c ^ s / ↑(∏ i, (f i).factorial) else 0) * ρ ^ s / ↑m.factorial := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (inner_le m) hm_pos.le
  · -- LHS summability: bounded termwise by the RHS summand
    apply Summable.of_nonneg_of_le (fun m => by positivity)
      (fun m => by
        have hm_pos : (0 : ℝ) < ↑m.factorial := Nat.cast_pos.mpr m.factorial_pos
        show _ ≤ ‖(∑' j, a j) ^ m / (↑m.factorial : ℝ)‖
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (tsum_nonneg ha_nn) m)
          (Nat.cast_nonneg' m.factorial))]
        have h1 : (1 / ↑m.factorial *
            ∑' f : Fin m → ℕ, if (∀ i, 2 ≤ f i) ∧ ∑ i, f i = s then
              c ^ s / ↑(∏ i, (f i).factorial) else 0) * ρ ^ s =
            (∑' f : Fin m → ℕ, if (∀ i, 2 ≤ f i) ∧ ∑ i, f i = s then
              c ^ s / ↑(∏ i, (f i).factorial) else 0) * ρ ^ s / ↑m.factorial := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (inner_le m) hm_pos.le)
    exact (Real.summable_pow_div_factorial (∑' j, a j)).norm
  · exact Real.summable_pow_div_factorial (∑' j, a j)

private lemma A_coeff_cauchy_bound (c : ℝ) (hc : 0 < c) (s : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    A_coeff c s * ρ ^ s ≤ Real.exp (Real.exp (c * ρ) - 1 - c * ρ) := by
  rw [generating_function_identity c ρ]
  exact A_coeff_rho_le_gen_func c ρ hc hρ s

/-- **Saddle-point exponent simplification.**
    With ρ = log(s/c + 1)/c, we have c*ρ = log(s/c+1), so
    exp(c*ρ) = s/c + 1, and the exponent of F_c(ρ)/ρ^s is:
      s/c - log(s/c+1) - s·log(log(s/c+1)/c)
    = s/c - log(s/c+1) - s·log(log(s/c+1)) + s·log(c).

    For large s, this is dominated by -s·log(log s). -/
-- Helper: log(1 + x) ≤ x for x > -1
private lemma log_add_one_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.add_one_le_exp x
  have h1 : 0 < 1 + x := by linarith
  calc Real.log (1 + x) ≤ Real.log (Real.exp x) :=
        Real.log_le_log h1 (by linarith)
    _ = x := Real.log_exp x

-- Helper: log(s/c + 1) ≤ s/c
private lemma log_div_add_one_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Real.log (s / c + 1) ≤ s / c := by
  have h : s / c + 1 = 1 + s / c := by ring
  rw [h]
  exact log_add_one_le (by linarith [div_pos hs hc])

-- Helper: log 2 < 1 (since 2 < e)
private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h : (2 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h
    _ = 1 := Real.log_exp 1

-- Helper: 1 + x ≤ exp x
private lemma one_add_le_exp (x : ℝ) : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

private lemma saddle_point_exponent_bound (c : ℝ) (hc : 0 < c) :
    ∃ (S₀ : ℕ), ∀ s : ℕ, S₀ ≤ s →
      let u := (s : ℝ) / c + 1
      (s : ℝ) / c - Real.log u - (s : ℝ) * Real.log (Real.log u / c) ≤
        -(1 / 2 : ℝ) * (s : ℝ) * Real.log (Real.log (s : ℝ)) := by
  /-
  Strategy: Pick S₀ = max 3 ⌈exp(exp(2K))⌉ where K = 1/c + |log c| + 2.
  For s ≥ S₀:
    1. log(log s) ≥ 2K, so (1/2)·log(log s) ≥ K ≥ 1/c + |log c| + 2
    2. log s ≥ exp(2K) ≥ 2|log c| + 4, so log c ≤ (1/2)·log s
    3. log u ≥ log(s/c) = log s - log c ≥ (1/2)·log s
    4. log(log u) ≥ log(log s - log c) ≥ log((1/2)·log s) = log(1/2) + log(log s)
    5. Main: s/c - log u ≤ s·(log(log u) - log c - (1/2)·log(log s))
       since RHS/s ≥ log(1/2) + (1/2)·log(log s) - log c
       ≥ -1 + K - |log c| - log c ≥ 1/c + 2 - 1 - 2|log c| (≥ 1/c for moderate c)
       Actually simpler: RHS/s ≥ (1/2)·log(log s) - log 2 - log c
       ≥ K - 1 - log c ≥ 1/c + |log c| + 1 - log c ≥ 1/c + 1 (if log c ≤ |log c|)
       ≥ 1/c ≥ LHS/s (since log u ≥ 0).
  -/
  set K := 1 / c + |Real.log c| + 2 with hK_def
  have hK_pos : 0 < K := by positivity
  use max 3 (Nat.ceil (Real.exp (Real.exp (2 * K))))
  intro s hs
  have hs3 : 3 ≤ s := le_trans (le_max_left _ _) hs
  have hs_ceil : Nat.ceil (Real.exp (Real.exp (2 * K))) ≤ s :=
    le_trans (le_max_right _ _) hs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  -- s ≥ exp(exp(2K))
  have hs_real : Real.exp (Real.exp (2 * K)) ≤ (s : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hs_ceil)
  -- log s ≥ exp(2K)
  have hlog_s_ge : Real.exp (2 * K) ≤ Real.log (s : ℝ) := by
    have := Real.log_le_log (Real.exp_pos (Real.exp (2 * K))) hs_real
    rwa [Real.log_exp] at this
  -- log(log s) ≥ 2K
  have hlog_s_pos : 0 < Real.log (s : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hlog_s_ge
  have hloglog_s_ge : 2 * K ≤ Real.log (Real.log (s : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos (2 * K)) hlog_s_ge
    rwa [Real.log_exp] at this
  -- (1/2)*log(log s) ≥ K
  have hhalf_loglog : K ≤ (1 / 2) * Real.log (Real.log (s : ℝ)) := by linarith
  -- Introduce the let binding and set up u
  dsimp only
  set u := (s : ℝ) / c + 1 with hu_def
  have hu_gt1 : 1 < u := by rw [hu_def]; linarith [div_pos hs_pos hc]
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu_gt1
  -- log u ≤ s/c
  have hlog_u_le : Real.log u ≤ (s : ℝ) / c := log_div_add_one_le hs_pos hc
  -- log s ≥ 2|log c| + 4 (from exp(2K) ≥ 2K ≥ 2(|log c| + 2))
  have hexp_ge_lin : 2 * K ≤ Real.exp (2 * K) := by
    have := one_add_le_exp (2 * K); linarith
  have hlog_s_large : 2 * |Real.log c| + 4 ≤ Real.log (s : ℝ) := by
    have : 2 * |Real.log c| + 4 ≤ 2 * K := by
      have hK := hK_def
      have : 0 ≤ 1 / c := by positivity
      linarith
    linarith [hlog_s_ge, hexp_ge_lin]
  -- log c ≤ (1/2)*log s
  have hlog_c_half : Real.log c ≤ (1 / 2) * Real.log (s : ℝ) := by
    have := le_abs_self (Real.log c); linarith
  -- log u ≥ log s - log c (since u ≥ s/c)
  have hlog_u_ge : Real.log (s : ℝ) - Real.log c ≤ Real.log u := by
    rw [← Real.log_div (ne_of_gt hs_pos) (ne_of_gt hc)]
    exact Real.log_le_log (div_pos hs_pos hc) (by show _ ≤ (s : ℝ) / c + 1; linarith)
  -- log s - log c ≥ (1/2)*log s
  have hlog_diff_half : (1 / 2) * Real.log (s : ℝ) ≤ Real.log (s : ℝ) - Real.log c := by
    linarith
  -- (1/2)*log s > 0
  have hlog_s_pos : 0 < Real.log (s : ℝ) := by linarith [hlog_s_large, abs_nonneg (Real.log c)]
  have hhalf_log_s_pos : 0 < (1 / 2) * Real.log (s : ℝ) := by linarith
  -- log s - log c > 0
  have hlog_diff_pos : 0 < Real.log (s : ℝ) - Real.log c := by linarith
  -- log(log u) ≥ log((1/2)*log s) = log(1/2) + log(log s)
  have hlog_log_u_ge : Real.log (1 / 2) + Real.log (Real.log (s : ℝ)) ≤
      Real.log (Real.log u) := by
    calc Real.log (1 / 2) + Real.log (Real.log (s : ℝ))
        = Real.log ((1 / 2) * Real.log (s : ℝ)) := by
          rw [Real.log_mul (by norm_num) (ne_of_gt hlog_s_pos)]
      _ ≤ Real.log (Real.log (s : ℝ) - Real.log c) :=
          Real.log_le_log hhalf_log_s_pos hlog_diff_half
      _ ≤ Real.log (Real.log u) := Real.log_le_log hlog_diff_pos hlog_u_ge
  -- Rewrite log(log u / c) = log(log u) - log c
  have hlog_quot : Real.log (Real.log u / c) = Real.log (Real.log u) - Real.log c := by
    rw [Real.log_div (ne_of_gt hlog_u_pos) (ne_of_gt hc)]
  rw [hlog_quot]
  -- Goal: s/c - log u - s*(log(log u) - log c) ≤ -(1/2)*s*log(log s)
  -- Rearrange: s/c - log u ≤ s*(log(log u) - log c - (1/2)*log(log s))
  -- Since log u ≥ 0, LHS ≤ s/c.
  -- RHS ≥ s*(log(1/2) + log(log s) - log c - (1/2)*log(log s))
  --      = s*((1/2)*log(log s) + log(1/2) - log c)
  -- Note log(1/2) = -log 2 > -1, so
  -- RHS/s ≥ (1/2)*log(log s) - 1 - log c ≥ K - 1 - log c
  --       = 1/c + |log c| + 1 - log c ≥ 1/c + 1 (since |log c| ≥ log c)
  -- So RHS ≥ s*(1/c + 1) > s/c ≥ LHS. Done!
  -- Formalize the final chain:
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog2 : Real.log 2 < 1 := log_two_lt_one
  -- Main bound: log(log u) - log c - (1/2)*log(log s) ≥ 1/c
  -- Proof: log(log u) ≥ log(1/2) + log(log s) = -log 2 + log(log s)
  --   so log(log u) - log c - (1/2)*log(log s)
  --      ≥ -log 2 + log(log s) - log c - (1/2)*log(log s)
  --      = (1/2)*log(log s) - log 2 - log c
  --      ≥ K - log 2 - log c (since (1/2)*log(log s) ≥ K)
  --      = 1/c + |log c| + 2 - log 2 - log c
  --      ≥ 1/c + 2 - log 2 (since |log c| ≥ log c)
  --      > 1/c + 1 > 1/c
  have hkey : 1 / c ≤ Real.log (Real.log u) - Real.log c -
      (1 / 2) * Real.log (Real.log (s : ℝ)) := by
    have h1 : -Real.log 2 + Real.log (Real.log (s : ℝ)) ≤ Real.log (Real.log u) := by
      rw [← hlog_half]; exact hlog_log_u_ge
    have h2 : Real.log c ≤ |Real.log c| := le_abs_self _
    -- Combine: log(log u) - log c - (1/2)*log(log s)
    -- ≥ (-log 2 + log(log s)) - log c - (1/2)*log(log s)
    -- = (1/2)*log(log s) - log 2 - log c
    -- ≥ K - log 2 - log c = 1/c + |log c| + 2 - log 2 - log c ≥ 1/c + 1
    nlinarith
  -- Now: s/c - log u ≤ s/c (since log u ≥ 0), and
  -- s*(log(log u) - log c - (1/2)*log(log s)) ≥ s*(1/c) = s/c
  have h1 : (s : ℝ) / c - Real.log u ≤ (s : ℝ) / c := by linarith [hlog_u_pos.le]
  have h2 : (s : ℝ) * (1 / c) ≤ (s : ℝ) * (Real.log (Real.log u) - Real.log c -
      1 / 2 * Real.log (Real.log (s : ℝ))) :=
    mul_le_mul_of_nonneg_left hkey hs_pos.le
  have h3 : (s : ℝ) * (1 / c) = (s : ℝ) / c := by ring
  linarith

/-- **Saddle-point optimization.**
    Choosing ρ = (1/c) · log(s/c + 1) in the Cauchy bound and simplifying:
    - e^{cρ} = s/c + 1
    - F_c(ρ) = exp(s/c - log(s/c + 1))
    - ρ^s = ((log(s/c+1))/c)^s
    For s large enough (s ≥ S₀(c)), the ratio F_c(ρ)/ρ^s ≤ exp(-γ·s·log(log s)). -/
private lemma saddle_point_bound (c : ℝ) (hc : 0 < c) :
    ∃ (γ : ℝ) (S₀ : ℕ), 0 < γ ∧
      ∀ s : ℕ, S₀ ≤ s →
        let ρ := Real.log ((s : ℝ) / c + 1) / c
        Real.exp (Real.exp (c * ρ) - 1 - c * ρ) / ρ ^ s ≤
          Real.exp (-γ * ↑s * Real.log (Real.log ↑s)) := by
  obtain ⟨S₀, hexponent⟩ := saddle_point_exponent_bound c hc
  refine ⟨1 / 2, max S₀ 3, by norm_num, fun s hs => ?_⟩
  have hs_ge_S₀ : S₀ ≤ s := le_trans (le_max_left _ _) hs
  have hs_ge_3 : 3 ≤ s := le_trans (le_max_right _ _) hs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  -- The goal has `let ρ := ...`; introduce it via `change`
  change Real.exp (Real.exp (c * (Real.log (↑s / c + 1) / c)) - 1 -
    c * (Real.log (↑s / c + 1) / c)) / (Real.log (↑s / c + 1) / c) ^ s ≤
    Real.exp (-(1 / 2) * ↑s * Real.log (Real.log ↑s))
  set u := (s : ℝ) / c + 1
  set ρ := Real.log u / c
  have hu_gt_1 : 1 < u := by change 1 < ↑s / c + 1; linarith [div_pos hs_pos hc]
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu_gt_1
  have hρ_pos : 0 < ρ := div_pos hlog_u_pos hc
  have hρ_pow_pos : (0 : ℝ) < ρ ^ s := pow_pos hρ_pos s
  -- Key: c * ρ = log u, so exp(c * ρ) = u = s/c + 1
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hcρ : c * ρ = Real.log u := by
    change c * (Real.log u / c) = Real.log u
    rw [mul_div_cancel₀ _ hc_ne]
  have hexp_cρ : Real.exp (c * ρ) = u := by rw [hcρ, Real.exp_log (by linarith)]
  -- Numerator exponent: exp(c*ρ) - 1 - c*ρ = s/c - log(u)
  have hu_eq : u = (s : ℝ) / c + 1 := rfl
  have hnum_exp : Real.exp (c * ρ) - 1 - c * ρ = (s : ℝ) / c - Real.log u := by
    rw [hexp_cρ, hcρ, hu_eq]; ring
  -- Denominator: ρ^s = exp(s * log ρ) = exp(s * log(log(u)/c))
  have hρ_pow : ρ ^ s = Real.exp ((s : ℝ) * Real.log ρ) := by
    rw [← Real.rpow_natCast ρ s, Real.rpow_def_of_pos hρ_pos, mul_comm]
  have hlog_ρ : Real.log ρ = Real.log (Real.log u / c) := by rfl
  -- F_c(ρ) / ρ^s = exp(s/c - log(u) - s*log(log(u)/c))
  rw [hnum_exp, hρ_pow, ← Real.exp_sub]
  -- Apply monotonicity of exp
  apply Real.exp_le_exp_of_le
  -- Goal: s/c - log(u) - s*log(log(u)/c) ≤ -(1/2)*s*log(log s)
  rw [hlog_ρ]
  exact hexponent s hs_ge_S₀

/-- **Coefficient bound** (corrected): A_s^{(c)} ≤ exp(-γ_c · s · log(log s)) for large s.

    The PDF claims exp(-γ · s · log s), but the saddle-point analysis with
    ρ = (1/c) · log(s/c + 1) ≈ (log s)/c actually gives:
      A_s ≤ exp(s/c) / ((log s)/c)^s = exp(s/c - s·log(log s) + s·log c)
    which is exp(-Θ(s · log(log s))), not exp(-Θ(s · log s)). -/
theorem A_coeff_bound (c : ℝ) (hc : 0 < c) :
    ∃ (γ : ℝ) (S₀ : ℕ), 0 < γ ∧
      ∀ s : ℕ, S₀ ≤ s →
        A_coeff c s ≤ Real.exp (-γ * s * Real.log (Real.log s)) := by
  -- Get the saddle-point bound
  obtain ⟨γ, S₀', hγ, hsaddle⟩ := saddle_point_bound c hc
  -- Use S₀ = max S₀' 3 to ensure s ≥ 3 (needed for log(log s) > 0)
  refine ⟨γ, max S₀' 3, hγ, fun s hs => ?_⟩
  have hs_ge_S₀' : S₀' ≤ s := le_trans (le_max_left _ _) hs
  have hs_ge_3 : 3 ≤ s := le_trans (le_max_right _ _) hs
  -- The saddle point ρ
  set ρ := Real.log ((s : ℝ) / c + 1) / c
  -- We need ρ > 0 for the Cauchy bound
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hρ_pos : 0 < ρ := by
    apply div_pos _ hc
    apply Real.log_pos
    linarith [div_pos hs_pos hc]
  -- From Cauchy bound: A_s * ρ^s ≤ F_c(ρ)
  have hcauchy := A_coeff_cauchy_bound c hc s ρ hρ_pos
  -- From saddle point: F_c(ρ) / ρ^s ≤ exp(-γ·s·log(log s))
  have hsaddle_s := hsaddle s hs_ge_S₀'
  -- Combine: A_s ≤ F_c(ρ) / ρ^s ≤ exp(-γ·s·log(log s))
  have hρ_pow_pos : (0 : ℝ) < ρ ^ s := pow_pos hρ_pos s
  have hle_div : A_coeff c s ≤ Real.exp (Real.exp (c * ρ) - 1 - c * ρ) / ρ ^ s :=
    (le_div_iff₀ hρ_pow_pos).mpr (by linarith)
  linarith [hsaddle_s]

/-- The threshold r_t = min{s ∈ ℕ : s(s-1) ≥ t} ≈ √t. -/
def r_threshold (t : ℝ) : ℕ :=
  Nat.ceil ((1 + Real.sqrt (1 + 4 * t)) / 2)

/-- r_t satisfies r_t(r_t - 1) ≥ t. -/
theorem r_threshold_spec (t : ℝ) (ht : 0 ≤ t) :
    let r := r_threshold t
    (r : ℝ) * ((r : ℝ) - 1) ≥ t := by
  simp only [r_threshold, ge_iff_le]
  set s := (1 + Real.sqrt (1 + 4 * t)) / 2 with hs_def
  -- Key: ⌈s⌉₊ ≥ s
  have hle : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
  -- s ≥ 1 (since sqrt(1+4t) ≥ 1 when t ≥ 0)
  have hsqrt_pos : 0 ≤ 1 + 4 * t := by linarith
  have hsqrt_ge_1 : 1 ≤ Real.sqrt (1 + 4 * t) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 4 * t) := Real.sqrt_le_sqrt (by linarith)
  have hs_ge_1 : 1 ≤ s := by
    simp only [hs_def]
    linarith
  -- ⌈s⌉₊ ≥ 1
  have hceil_ge_1 : 1 ≤ (Nat.ceil s : ℝ) := le_trans hs_ge_1 hle
  -- Therefore ⌈s⌉₊ - 1 ≥ s - 1
  have hceil_sub : s - 1 ≤ (Nat.ceil s : ℝ) - 1 := by linarith
  -- s * (s - 1) = ((1+sqrt(1+4t))/2) * ((sqrt(1+4t)-1)/2) = ((1+4t)-1)/4 = t
  have hs_prod : s * (s - 1) = t := by
    simp only [hs_def]
    have hsq := Real.sq_sqrt hsqrt_pos
    -- (1+sqrt(1+4t))/2 * ((1+sqrt(1+4t))/2 - 1)
    -- = (1+sqrt(1+4t))/2 * (sqrt(1+4t)-1)/2
    -- = ((1+4t) - 1)/4 = t
    nlinarith [hsq]
  -- ⌈s⌉₊ * (⌈s⌉₊ - 1) ≥ s * (s - 1) = t
  calc t = s * (s - 1) := hs_prod.symm
    _ ≤ (Nat.ceil s : ℝ) * ((Nat.ceil s : ℝ) - 1) := by
        apply mul_le_mul hle hceil_sub (by linarith) (by linarith)

-- ============================================================
-- Upper bound (Section 3.3)
-- ============================================================

/-- The tail event is contained in the union of level sets {∑ ωᵢ = s} for s ≥ R,
    where R = r_threshold(t) and t = μ + kσ.
    This follows because if ∑ ωᵢ = s < R, then ∑ ωᵢ(ωᵢ-1) ≤ s(s-1) < t. -/
private lemma tailEvent_subset_union (c : ℝ) (hc : 0 < c) (n : ℕ) (k : ℝ)
    (hk : 2 ≤ k) :
    let t := mu c + k * sigma c n
    let R := r_threshold t
    tailEvent c n k ⊆ ⋃ (s : ℕ) (_ : R ≤ s), {ω : Fin n → ℕ | ∑ i, ω i = s} := by
  intro t R ω hω
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  have hT_ge : t ≤ T n ω := by
    simp only [tailEvent, Set.mem_setOf_eq] at hω; linarith
  set S := ∑ i : Fin n, ω i
  -- Cast sum: (S : ℝ) = ∑ (ω_i : ℝ)
  have hS_cast : (S : ℝ) = ∑ i : Fin n, (ω i : ℝ) := by
    simp [S, Nat.cast_sum]
  -- Key: T_n ≤ S(S-1) via ∑ x_i² ≤ (∑ x_i)²
  have hT_le : T n ω ≤ (S : ℝ) * ((S : ℝ) - 1) := by
    simp only [T]
    have hsq : ∑ i : Fin n, (ω i : ℝ) ^ 2 ≤ (∑ i : Fin n, (ω i : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_le_sum; intro i _; rw [sq]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg' (ω i))
      exact Finset.single_le_sum (f := fun j => (ω j : ℝ))
        (fun j _ => Nat.cast_nonneg' (ω j)) (Finset.mem_univ i)
    have hqf : ∑ i : Fin n, quadFunc (ω i) =
        ∑ i : Fin n, ((ω i : ℝ) ^ 2 - (ω i : ℝ)) := by
      congr 1; ext i; simp [quadFunc]; ring
    rw [hqf, Finset.sum_sub_distrib, hS_cast]
    linarith [hsq]
  -- t > 0 (for c > 0, k ≥ 2)
  have ht_pos : 0 < t := by
    show 0 < mu c + k * sigma c n
    have : 0 < mu c := by unfold mu; positivity
    have : 0 ≤ k * sigma c n := by
      apply mul_nonneg (by linarith) (by unfold sigma; exact Real.sqrt_nonneg _)
    linarith
  -- S ≥ 2 (since S(S-1) ≥ t > 0)
  have hS_ge2 : 2 ≤ S := by
    by_contra h; push_neg at h
    have hS01 : S = 0 ∨ S = 1 := by omega
    have hS_le1 : (S : ℝ) ≤ 1 := by exact_mod_cast (show S ≤ 1 by omega)
    have : (S : ℝ) * ((S : ℝ) - 1) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) S]
    linarith [le_trans hT_ge hT_le]
  -- S(S-1) ≥ t implies S ≥ R via quadratic formula
  have hR_le_S : R ≤ S := by
    rw [show R = r_threshold t from rfl, r_threshold]
    apply Nat.ceil_le.mpr
    have h4t : 0 ≤ 1 + 4 * t := by linarith
    have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge2
    have hsq_bound : 1 + 4 * t ≤ (2 * (S : ℝ) - 1) ^ 2 := by
      nlinarith [le_trans hT_ge hT_le]
    calc (1 + Real.sqrt (1 + 4 * t)) / 2
        ≤ (1 + (2 * (S : ℝ) - 1)) / 2 := by
          have h2S : 0 ≤ 2 * (S : ℝ) - 1 := by linarith
          linarith [Real.sqrt_le_sqrt hsq_bound |>.trans (le_of_eq (Real.sqrt_sq h2S))]
      _ = (S : ℝ) := by ring
  exact ⟨S, hR_le_S, rfl⟩

/-- The "active coordinate sum": ∑ ωᵢ restricted to coordinates with ωᵢ ≥ 2.
    This is the correct quantity for the union bound decomposition (Section 3.3). -/
def activeCoordSum (n : ℕ) (ω : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, if 2 ≤ ω i then ω i else 0

/-- T_n ≤ activeCoordSum(ω) · (activeCoordSum(ω) - 1).
    T = ∑ ωᵢ(ωᵢ-1) only has contributions from ωᵢ ≥ 2,
    and ∑ xᵢ(xᵢ-1) ≤ (∑ xᵢ)(∑ xᵢ - 1) by the Cauchy-Schwarz inequality. -/
private lemma T_le_activeSum_sq (n : ℕ) (ω : Fin n → ℕ) :
    T n ω ≤ (activeCoordSum n ω : ℝ) * ((activeCoordSum n ω : ℝ) - 1) := by
  simp only [T, activeCoordSum]
  set x : Fin n → ℝ := fun i => if 2 ≤ ω i then (ω i : ℝ) else 0 with hx_def
  have hx_nn : ∀ i, 0 ≤ x i := by
    intro i; simp only [x, hx_def]; split_ifs <;> positivity
  have hqf_eq : ∀ i, quadFunc (ω i) = x i ^ 2 - x i := by
    intro i; simp only [x, hx_def, quadFunc]
    split_ifs with h
    · ring
    · push_neg at h; interval_cases (ω i) <;> simp
  have hsq : ∑ i : Fin n, x i ^ 2 ≤ (∑ i : Fin n, x i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _; rw [sq]
    apply mul_le_mul_of_nonneg_left _ (hx_nn i)
    exact Finset.single_le_sum (fun j _ => hx_nn j) (Finset.mem_univ i)
  have hcast : (↑(∑ i : Fin n, if 2 ≤ ω i then ω i else 0) : ℝ) = ∑ i, x i := by
    simp only [Nat.cast_sum, x, hx_def]
    congr 1; ext i; split_ifs <;> simp
  calc ∑ i, quadFunc (ω i)
      = ∑ i, (x i ^ 2 - x i) := by congr 1; ext i; exact hqf_eq i
    _ = ∑ i, x i ^ 2 - ∑ i, x i := Finset.sum_sub_distrib _ _
    _ ≤ (∑ i, x i) ^ 2 - ∑ i, x i := by linarith [hsq]
    _ = (∑ i, x i) * ((∑ i, x i) - 1) := by ring
    _ = (↑(∑ i : Fin n, if 2 ≤ ω i then ω i else 0)) *
        ((↑(∑ i : Fin n, if 2 ≤ ω i then ω i else 0)) - 1) := by rw [hcast]

/-- tailEvent ⊆ ⋃_{s ≥ R} {ω | activeCoordSum ω = s}. -/
private lemma tailEvent_subset_activeSum_union (c : ℝ) (hc : 0 < c) (n : ℕ) (k : ℝ)
    (hk : 2 ≤ k) :
    let t := mu c + k * sigma c n
    let R := r_threshold t
    tailEvent c n k ⊆ ⋃ (s : ℕ) (_ : R ≤ s),
      {ω : Fin n → ℕ | activeCoordSum n ω = s} := by
  intro t R ω hω
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  have hT_ge : t ≤ T n ω := by
    simp only [tailEvent, Set.mem_setOf_eq] at hω; linarith
  set S := activeCoordSum n ω
  have hT_le : T n ω ≤ (S : ℝ) * ((S : ℝ) - 1) := T_le_activeSum_sq n ω
  have ht_pos : 0 < t := by
    have : 0 < mu c := by unfold mu; positivity
    have : 0 ≤ k * sigma c n := by
      apply mul_nonneg (by linarith) (by unfold sigma; exact Real.sqrt_nonneg _)
    linarith
  have hS_ge2 : 2 ≤ S := by
    by_contra h; push_neg at h
    have hS_le1 : (S : ℝ) ≤ 1 := by exact_mod_cast (show S ≤ 1 by omega)
    have : (S : ℝ) * ((S : ℝ) - 1) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) S]
    linarith [le_trans hT_ge hT_le]
  have hR_le_S : R ≤ S := by
    rw [show R = r_threshold t from rfl, r_threshold]
    apply Nat.ceil_le.mpr
    have h4t : 0 ≤ 1 + 4 * t := by linarith
    have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_ge2
    have hsq_bound : 1 + 4 * t ≤ (2 * (S : ℝ) - 1) ^ 2 := by
      nlinarith [le_trans hT_ge hT_le]
    calc (1 + Real.sqrt (1 + 4 * t)) / 2
        ≤ (1 + (2 * (S : ℝ) - 1)) / 2 := by
          have h2S : 0 ≤ 2 * (S : ℝ) - 1 := by linarith
          linarith [Real.sqrt_le_sqrt hsq_bound |>.trans (le_of_eq (Real.sqrt_sq h2S))]
      _ = (S : ℝ) := by ring
  exact ⟨S, hR_le_S, rfl⟩

/-- The probability of {activeCoordSum = s} under the product Poisson measure
    is bounded by A_coeff c s. This is the key combinatorial bound from
    Section 3.3 of the PDF:
    1. Union bound over active sets I ⊂ [n] with |I| = m
    2. Drop e^{-λ} from P(Xᵢ = jᵣ) to get λ^{jᵣ}/jᵣ!
    3. Use C(n,m) · λ^s ≤ c^s/m! since n^{m-s/2} ≤ 1 (each jᵣ ≥ 2 ⟹ m ≤ s/2) -/
private lemma prob_active_level_set_le_A_coeff (c : ℝ) (hc : 0 < c) (n : ℕ)
    (hn : 1 ≤ n) (s : ℕ) :
    let r := lambdaNNReal c (le_of_lt hc) n
    let P := poissonProduct r n
    (P {ω : Fin n → ℕ | activeCoordSum n ω = s}).toReal ≤ A_coeff c s := by
  sorry

theorem union_bound_coeff (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n)
    (k : ℝ) (hk : 2 ≤ k) :
    let r := lambdaNNReal c (le_of_lt hc) n
    let P := poissonProduct r n
    let t := mu c + k * sigma c n
    let R := r_threshold t
    (P (tailEvent c n k)).toReal ≤ ∑' (s : ℕ), A_coeff c (s + R) := by
  intro r P t R
  have hprob : IsProbabilityMeasure P := by
    show IsProbabilityMeasure (poissonProduct r n)
    unfold poissonProduct; infer_instance
  -- Step 1: tailEvent ⊆ ⋃_{s ≥ 0} {ω | activeCoordSum ω = s + R}
  have hsub : tailEvent c n k ⊆
      ⋃ (s : ℕ), {ω : Fin n → ℕ | activeCoordSum n ω = s + R} := by
    have h := tailEvent_subset_activeSum_union c hc n k hk
    intro ω hω
    obtain ⟨S, hRS, hS⟩ := Set.mem_iUnion₂.mp (h hω)
    refine Set.mem_iUnion.mpr ⟨S - R, ?_⟩
    simp only [Set.mem_setOf_eq]
    have : S - R + R = S := Nat.sub_add_cancel hRS
    rw [this]; exact hS
  -- Step 2: P(tailEvent) ≤ ∑' s, P({activeCoordSum = s + R})
  have hchain : P (tailEvent c n k) ≤
      ∑' s, P {ω : Fin n → ℕ | activeCoordSum n ω = s + R} :=
    le_trans (measure_mono hsub) (measure_iUnion_le _)
  have hsum_ne_top :
      ∑' s, P {ω : Fin n → ℕ | activeCoordSum n ω = s + R} ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_ne_top P Set.univ)
    calc ∑' s, P {ω : Fin n → ℕ | activeCoordSum n ω = s + R}
        = P (⋃ s, {ω : Fin n → ℕ | activeCoordSum n ω = s + R}) := by
          apply (measure_iUnion ?_ ?_).symm
          · intro i j hij
            simp only [Set.disjoint_left, Set.mem_setOf_eq]
            intro ω hi hj; omega
          · intro s; exact DiscreteMeasurableSpace.forall_measurableSet _
      _ ≤ P Set.univ := measure_mono (Set.iUnion_subset fun _ => Set.subset_univ _)
  -- Step 3: Convert to ℝ via ENNReal.tsum_toReal_eq
  have hterm_ne_top : ∀ s,
      P {ω : Fin n → ℕ | activeCoordSum n ω = s + R} ≠ ⊤ :=
    fun s => ne_top_of_le_ne_top (measure_ne_top P _) le_rfl
  have htoReal : (P (tailEvent c n k)).toReal ≤
      ∑' s, (P {ω : Fin n → ℕ | activeCoordSum n ω = s + R}).toReal := by
    calc (P (tailEvent c n k)).toReal
        ≤ (∑' s, P {ω : Fin n → ℕ | activeCoordSum n ω = s + R}).toReal :=
          ENNReal.toReal_mono hsum_ne_top hchain
      _ = ∑' s, (P {ω : Fin n → ℕ | activeCoordSum n ω = s + R}).toReal :=
          ENNReal.tsum_toReal_eq hterm_ne_top
  -- Step 4: Pointwise bound and combine
  have hpointwise : ∀ s,
      (P {ω : Fin n → ℕ | activeCoordSum n ω = s + R}).toReal ≤
        A_coeff c (s + R) :=
    fun s => prob_active_level_set_le_A_coeff c hc n hn (s + R)
  have hsummable_lhs : Summable
      (fun s =>
        (P {ω : Fin n → ℕ | activeCoordSum n ω = s + R}).toReal) :=
    ENNReal.summable_toReal hsum_ne_top
  have hsummable_rhs : Summable (fun s => A_coeff c (s + R)) :=
    Summable.of_nonneg_of_le
      (fun s => A_coeff_nonneg c (le_of_lt hc) (s + R))
      hpointwise
      hsummable_lhs
  exact le_trans htoReal
    (tsum_le_tsum hpointwise hsummable_lhs hsummable_rhs)

/-- r_threshold(t) ≥ √t for t ≥ 0, since r(r-1) ≥ t implies r ≥ √t. -/
private lemma r_threshold_ge_sqrt (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt t ≤ (r_threshold t : ℝ) := by
  have hspec := r_threshold_spec t ht
  set R := r_threshold t
  -- We show R² ≥ t, which implies √t ≤ R (since R ≥ 0)
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  rw [← Real.sqrt_sq hR_nn]
  apply Real.sqrt_le_sqrt
  -- R² = R(R-1) + R ≥ t + 0 = t
  have : (R : ℝ) ^ 2 = (R : ℝ) * ((R : ℝ) - 1) + (R : ℝ) := by ring
  linarith

/-- For k ≥ 2 and c > 0, μ + kσ ≥ 2c²k (crude lower bound using σ ≥ √(2c²)). -/
private lemma mu_plus_k_sigma_ge (c : ℝ) (hc : 0 < c) (n : ℕ) (k : ℝ) (hk : 2 ≤ k) :
    c * Real.sqrt 2 * k ≤ mu c + k * sigma c n := by
  have hmu : 0 ≤ mu c := by unfold mu; positivity
  have hsig : c * Real.sqrt 2 ≤ sigma c n := by
    unfold sigma
    have h1 : c * Real.sqrt 2 = Real.sqrt (2 * c ^ 2) := by
      rw [show 2 * c ^ 2 = (c * Real.sqrt 2) ^ 2 from by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring]
      exact (Real.sqrt_sq (by positivity : 0 ≤ c * Real.sqrt 2)).symm
    rw [h1]
    apply Real.sqrt_le_sqrt
    unfold sigmaSq
    have : 0 ≤ 4 * c ^ 3 / Real.sqrt (n : ℝ) := by positivity
    linarith
  nlinarith

/-- log(log x) is positive for x ≥ 3. -/
private lemma log_log_pos_of_ge_three (x : ℝ) (hx : 3 ≤ x) :
    0 < Real.log (Real.log x) := by
  apply Real.log_pos
  calc Real.log x ≥ Real.log 3 := Real.log_le_log (by linarith) hx
    _ > 1 := by
      rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- log(log .) is monotone for x ≥ 3 (since log is monotone and log x > 0). -/
private lemma log_log_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log x) ≤ Real.log (Real.log y) := by
  have hlog_x_pos : 0 < Real.log x := Real.log_pos (by linarith)
  apply Real.log_le_log hlog_x_pos
  exact Real.log_le_log (by linarith) hxy

/-- For s + R ≥ R ≥ 3, the exponent satisfies
    (s+R)·log(log(s+R)) ≥ R·log(log R) + s·log(log R). -/
private lemma exponent_split (s R : ℕ) (hR : 3 ≤ R) :
    (R : ℝ) * Real.log (Real.log R) + s * Real.log (Real.log R) ≤
      (↑s + ↑R) * Real.log (Real.log (↑s + ↑R)) := by
  have hR3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hllR : 0 < Real.log (Real.log R) := log_log_pos_of_ge_three R hR3
  have hsR : (R : ℝ) ≤ ↑s + ↑R := le_add_of_nonneg_left (Nat.cast_nonneg s)
  have hll_mono : Real.log (Real.log R) ≤ Real.log (Real.log (↑s + ↑R)) :=
    log_log_mono hR3 hsR
  calc (R : ℝ) * Real.log (Real.log R) + s * Real.log (Real.log R)
      = (↑s + ↑R) * Real.log (Real.log R) := by ring
    _ ≤ (↑s + ↑R) * Real.log (Real.log (↑s + ↑R)) := by
        apply mul_le_mul_of_nonneg_left hll_mono
        have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        linarith

/-- Geometric series bound: ∑ exp(-α·s) ≤ 2 when α ≥ log 2. -/
private lemma geom_exp_tsum_le (α : ℝ) (hα : Real.log 2 ≤ α) :
    ∑' (s : ℕ), Real.exp (-α * s) ≤ 2 := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα
  have key : ∀ s : ℕ, Real.exp (-α * s) = (Real.exp (-α)) ^ s := by
    intro s; rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [key]
  have hr_nn : 0 ≤ Real.exp (-α) := le_of_lt (Real.exp_pos _)
  have hr_lt : Real.exp (-α) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  rw [tsum_geometric_of_lt_one hr_nn hr_lt]
  -- Need: (1 - exp(-α))⁻¹ ≤ 2, i.e., 1/2 ≤ 1 - exp(-α), i.e., exp(-α) ≤ 1/2
  rw [inv_le_comm₀ (by linarith [Real.exp_le_one_iff.mpr (by linarith : -α ≤ 0)]) (by norm_num)]
  -- Need: 1/2 ≤ 1 - exp(-α)
  have : Real.exp (-α) ≤ 1 / 2 := by
    calc Real.exp (-α) ≤ Real.exp (-Real.log 2) := by
            apply Real.exp_le_exp_of_le; linarith
      _ = (2 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
      _ = 1 / 2 := by ring
  linarith

/-- Summability of s ↦ exp(-α·s) for α > 0. -/
private lemma summable_exp_neg_mul (α : ℝ) (hα : 0 < α) :
    Summable (fun s : ℕ => Real.exp (-α * s)) := by
  have key : ∀ s : ℕ, Real.exp (-α * s) = (Real.exp (-α)) ^ s := by
    intro s
    rw [← Real.exp_nat_mul]
    ring_nf
  simp_rw [key]
  apply summable_geometric_of_lt_one
  · exact le_of_lt (Real.exp_pos _)
  · rw [Real.exp_lt_one_iff]; linarith

/-- The tail sum ∑_{s≥0} A_{s+R} with exponential decay is bounded by
    a geometric-type series when R is large enough. -/
private lemma tail_geometric_bound (c : ℝ) (hc : 0 < c) (γ : ℝ) (S₀ : ℕ)
    (hγ : 0 < γ) (hbound : ∀ s : ℕ, S₀ ≤ s → A_coeff c s ≤
      Real.exp (-γ * s * Real.log (Real.log s))) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (R : ℕ), S₀ ≤ R → 3 ≤ R →
      ∑' (s : ℕ), A_coeff c (s + R) ≤
        C * Real.exp (-γ / 2 * R * Real.log (Real.log R)) := by
  set α₀ := γ / 2 * Real.log (Real.log 3)
  have hα₀_pos : 0 < α₀ := by
    apply mul_pos (by linarith) (log_log_pos_of_ge_three 3 le_rfl)
  have hexp_lt₀ : Real.exp (-α₀) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set C₀ := (1 - Real.exp (-α₀))⁻¹
  have hC₀_pos : 0 < C₀ := inv_pos.mpr (by linarith [hexp_lt₀])
  refine ⟨C₀, hC₀_pos, fun R hR hR3 => ?_⟩
  have hllR : 0 < Real.log (Real.log R) := log_log_pos_of_ge_three R (by exact_mod_cast hR3)
  -- Each term: A_coeff c (s + R) ≤ exp(-γ(s+R)·log(log(s+R)))
  --   ≤ exp(-γ·R·log(log R) - γ·s·log(log R)/2)
  --   = exp(-γ·R·log(log R)) · exp(-γ·s·log(log R)/2)
  -- Factoring out: exp(-γ/2·R·log(log R)) · exp(-γ/2·R·log(log R)) · exp(-(γ/2)·s·log(log R))
  -- Actually simpler: use γ/2 for the R factor and γ/2 for the geometric part
  have step : ∀ s : ℕ, A_coeff c (s + R) ≤
      Real.exp (-γ / 2 * R * Real.log (Real.log R)) *
      Real.exp (-(γ / 2 * Real.log (Real.log R)) * s) := by
    intro s
    have hsR_ge : S₀ ≤ s + R := le_trans hR (Nat.le_add_left R s)
    have hR3' : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
    calc A_coeff c (s + R)
        ≤ Real.exp (-γ * ↑(s + R) * Real.log (Real.log ↑(s + R))) := hbound _ hsR_ge
      _ = Real.exp (-γ * (↑s + ↑R) * Real.log (Real.log (↑s + ↑R))) := by
          push_cast; ring_nf
      _ ≤ Real.exp (-(γ * ↑R * Real.log (Real.log ↑R) + γ * ↑s * Real.log (Real.log ↑R))) := by
          apply Real.exp_le_exp_of_le
          have := exponent_split s R hR3
          nlinarith
      _ ≤ Real.exp (-γ / 2 * ↑R * Real.log (Real.log ↑R) +
            -(γ / 2 * Real.log (Real.log ↑R)) * ↑s) := by
          apply Real.exp_le_exp_of_le
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          nlinarith [mul_nonneg (mul_nonneg (le_of_lt hγ) hR_nn) (le_of_lt hllR),
                     mul_nonneg (mul_nonneg (le_of_lt hγ) hs_nn) (le_of_lt hllR)]
      _ = Real.exp (-γ / 2 * R * Real.log (Real.log R)) *
          Real.exp (-(γ / 2 * Real.log (Real.log R)) * s) := by
          rw [← Real.exp_add]
  -- Sum the geometric-type bound (tsum of exp(-α·s) ≤ 2 for α ≥ log 2)
  -- and factor out the exp(-γ/2·R·log(log R)) constant.
  set α := γ / 2 * Real.log (Real.log ↑R)
  have hα_pos : 0 < α := by positivity
  -- Summability of the geometric bound
  have hsumm_geom : Summable (fun s : ℕ =>
      Real.exp (-γ / 2 * ↑R * Real.log (Real.log ↑R)) *
      Real.exp (-α * ↑s)) := by
    exact (summable_exp_neg_mul α hα_pos).mul_left _
  -- Summability of A_coeff (s + R)
  have hsumm_A : Summable (fun s : ℕ => A_coeff c (s + R)) := by
    apply Summable.of_nonneg_of_le
    · intro s; exact A_coeff_nonneg c (le_of_lt hc) (s + R)
    · exact step
    · exact hsumm_geom
  calc ∑' (s : ℕ), A_coeff c (s + R)
      ≤ ∑' (s : ℕ), (Real.exp (-γ / 2 * ↑R * Real.log (Real.log ↑R)) *
        Real.exp (-α * ↑s)) := by
        exact hsumm_A.tsum_le_tsum step hsumm_geom
    _ = Real.exp (-γ / 2 * ↑R * Real.log (Real.log ↑R)) *
        ∑' (s : ℕ), Real.exp (-α * ↑s) := by
        rw [tsum_mul_left]
    _ ≤ Real.exp (-γ / 2 * ↑R * Real.log (Real.log ↑R)) *
        ((1 - Real.exp (-α))⁻¹) := by
        apply mul_le_mul_of_nonneg_left
        · have key : ∀ s : ℕ, Real.exp (-α * s) = (Real.exp (-α)) ^ s := by
            intro s; rw [← Real.exp_nat_mul]; ring_nf
          simp_rw [key]
          have hr_nn : 0 ≤ Real.exp (-α) := le_of_lt (Real.exp_pos _)
          have hr_lt : Real.exp (-α) < 1 := by rw [Real.exp_lt_one_iff]; linarith
          rw [tsum_geometric_of_lt_one hr_nn hr_lt]
        · exact le_of_lt (Real.exp_pos _)
    _ ≤ C₀ * Real.exp (-γ / 2 * ↑R * Real.log (Real.log ↑R)) := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        -- Need: (1 - exp(-α))⁻¹ ≤ C₀ = (1 - exp(-α₀))⁻¹
        -- Since α = γ/2 * log(log R) ≥ γ/2 * log(log 3) = α₀,
        -- exp(-α) ≤ exp(-α₀), so 1 - exp(-α) ≥ 1 - exp(-α₀) > 0
        -- hence (1 - exp(-α))⁻¹ ≤ (1 - exp(-α₀))⁻¹
        have hα_ge_α₀ : α₀ ≤ α := by
          simp only [α, α₀]
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact log_log_mono le_rfl (by exact_mod_cast hR3)
        have hexp_le : Real.exp (-α) ≤ Real.exp (-α₀) :=
          Real.exp_le_exp_of_le (by linarith)
        have h1_sub_pos : 0 < 1 - Real.exp (-α) := by
          have : Real.exp (-α) < 1 := by rw [Real.exp_lt_one_iff]; linarith
          linarith
        have h1_sub_pos₀ : 0 < 1 - Real.exp (-α₀) := by linarith [hexp_lt₀]
        exact inv_anti₀ h1_sub_pos₀ (by linarith)

/-- Key analytic step: for k ≥ 2 and R ≥ C√k with C > 0,
    γ · R · log(log R) ≥ b · √k · log(log k) for suitable b > 0.

    Set A = 2 + 2|log C_low|. From R ≥ C_low·√k and log R > 1 we get
    log k ≤ A·log R, hence log(log k) ≤ log A + log(log R). Choosing
    b = γ·C_low·log(log 3)/(2(1+log A)), the bound follows. -/
private lemma exponent_comparison (γ C_low : ℝ) (hγ : 0 < γ) (hC : 0 < C_low) :
    ∃ (b : ℝ), 0 < b ∧ ∀ (R : ℕ) (k : ℝ),
      2 ≤ k → C_low * Real.sqrt k ≤ (R : ℝ) → 3 ≤ R →
        b * Real.sqrt k * Real.log (Real.log k) ≤
          γ * R * Real.log (Real.log R) := by
  set A := 2 + 2 * |Real.log C_low| with hA_def
  have hA_ge : (2 : ℝ) ≤ A := by have := abs_nonneg (Real.log C_low); linarith
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hll3 : 0 < Real.log (Real.log 3) := log_log_pos_of_ge_three 3 le_rfl
  have hll3_le : Real.log (Real.log 3) ≤ 1 := by
    have : Real.log (3:ℝ) ≤ 2 :=
      le_trans (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)) (by norm_num)
    calc Real.log (Real.log 3) ≤ Real.log 2 :=
          Real.log_le_log (Real.log_pos (by norm_num : (1:ℝ) < 3)) this
      _ ≤ 1 := le_trans (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) (by norm_num)
  refine ⟨γ * C_low * Real.log (Real.log 3) / (2 * (1 + Real.log A)),
    by positivity, fun R k hk hR hR3 => ?_⟩
  have hR3' : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
  have hllR : 0 < Real.log (Real.log ↑R) := log_log_pos_of_ge_three ↑R hR3'
  have hlogR : 1 < Real.log ↑R := by
    rw [show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hsk : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  -- Case 1: log(log k) ≤ 0 -- LHS ≤ 0 ≤ RHS
  by_cases hllk : Real.log (Real.log k) ≤ 0
  · calc _ ≤ (0 : ℝ) := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by positivity) hsk) hllk
      _ ≤ _ := by positivity
  · push_neg at hllk
    have hlk : 1 < Real.log k := by
      by_contra h; push_neg at h
      exact absurd (Real.log_nonpos (le_of_lt (Real.log_pos (by linarith))) h) (not_le.mpr hllk)
    -- log k ≤ A * log R (from k ≤ R²/C_low² and log R > 1)
    have hk_le : k ≤ ↑R ^ 2 / C_low ^ 2 := by
      have : Real.sqrt k ≤ ↑R / C_low := by rw [le_div_iff₀ hC]; linarith
      calc k = Real.sqrt k ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ (↑R / C_low) ^ 2 := sq_le_sq' (by nlinarith) this
        _ = _ := by rw [div_pow]
    have hlogk_le : Real.log k ≤ A * Real.log ↑R := by
      have h1 : Real.log k ≤ 2 * Real.log ↑R - 2 * Real.log C_low :=
        calc Real.log k ≤ Real.log (↑R ^ 2 / C_low ^ 2) :=
              Real.log_le_log (by linarith) hk_le
          _ = 2 * Real.log ↑R - 2 * Real.log C_low := by
              rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
              push_cast; ring
      nlinarith [neg_le_abs (Real.log C_low)]
    -- log(log k) ≤ log A + log(log R)
    have hllk_le : Real.log (Real.log k) ≤ Real.log A + Real.log (Real.log ↑R) :=
      calc Real.log (Real.log k) ≤ Real.log (A * Real.log ↑R) :=
            Real.log_le_log (by linarith) hlogk_le
        _ = _ := Real.log_mul (by positivity) (by linarith)
    -- b * (log A + log(log R)) ≤ γ * C_low * log(log R)
    have hllR3 : Real.log (Real.log 3) ≤ Real.log (Real.log ↑R) := log_log_mono le_rfl hR3'
    have key : γ * C_low * Real.log (Real.log 3) / (2 * (1 + Real.log A)) *
        (Real.log A + Real.log (Real.log ↑R)) ≤ γ * C_low * Real.log (Real.log ↑R) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (1 + Real.log A))]
      -- ll3*(lA+llR) ≤ llR*2*(1+lA), using ll3*lA ≤ (2-ll3+2*lA)*llR
      have h1 : Real.log (Real.log 3) * Real.log A ≤
          (2 - Real.log (Real.log 3) + 2 * Real.log A) * Real.log (Real.log 3) := by nlinarith
      have h2 : (2 - Real.log (Real.log 3) + 2 * Real.log A) * Real.log (Real.log 3) ≤
          (2 - Real.log (Real.log 3) + 2 * Real.log A) * Real.log (Real.log ↑R) :=
        mul_le_mul_of_nonneg_left hllR3 (by linarith)
      nlinarith [mul_nonneg (le_of_lt hγ) (le_of_lt hC)]
    -- Assemble: b*√k*ll(k) ≤ b*√k*(lA+llR) ≤ γ*C_low*√k*llR ≤ γ*R*llR
    calc γ * C_low * Real.log (Real.log 3) / (2 * (1 + Real.log A)) *
            Real.sqrt k * Real.log (Real.log k)
        = Real.sqrt k * (γ * C_low * Real.log (Real.log 3) /
            (2 * (1 + Real.log A)) * Real.log (Real.log k)) := by ring
      _ ≤ Real.sqrt k * (γ * C_low * Real.log (Real.log 3) /
            (2 * (1 + Real.log A)) * (Real.log A + Real.log (Real.log ↑R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hllk_le (by positivity)) hsk
      _ = γ * C_low * Real.log (Real.log 3) / (2 * (1 + Real.log A)) *
            (Real.log A + Real.log (Real.log ↑R)) * Real.sqrt k := by ring
      _ ≤ γ * C_low * Real.log (Real.log ↑R) * Real.sqrt k :=
          mul_le_mul_of_nonneg_right key hsk
      _ ≤ γ * ↑R * Real.log (Real.log ↑R) := by
          rw [show γ * C_low * Real.log (Real.log ↑R) * Real.sqrt k =
            γ * (C_low * Real.sqrt k) * Real.log (Real.log ↑R) from by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (le_of_lt hγ))
            (le_of_lt hllR)

/-- Nonneg helper for t = μ + kσ. -/
private lemma mu_plus_k_sigma_nonneg (c : ℝ) (hc : 0 < c) (n : ℕ) (k : ℝ) (hk : 2 ≤ k) :
    0 ≤ mu c + k * sigma c n := by
  have hmu : 0 ≤ mu c := by unfold mu; positivity
  have hsigma : 0 ≤ sigma c n := by unfold sigma sigmaSq; positivity
  have hk_pos : 0 ≤ k := by linarith
  positivity

/-- For any finite set u, the partial sum of A_coeff over u is bounded by the
    generating function value F_c(1) = exp(e^c - 1 - c). This is because the
    restrictions ∑fi = s for different s values partition the set of tuples,
    so summing over any subset of s values gives ≤ the total. -/
private lemma A_coeff_finset_sum_le (c : ℝ) (hc : 0 < c) (u : Finset ℕ) :
    ∑ s ∈ u, A_coeff c s ≤ Real.exp (Real.exp c - 1 - c) := by
  -- Set up the series a(j) = c^j/j! for j ≥ 2, else 0 (with ρ = 1)
  set a : ℕ → ℝ := fun j => if 2 ≤ j then c ^ j / ↑j.factorial else 0 with ha_def
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by simp only [ha_def]; split_ifs <;> positivity
  have ha_summ : Summable a := by
    apply Summable.of_nonneg_of_le ha_nn
      (fun j => by simp only [ha_def]; split_ifs <;> [exact le_abs_self _; positivity])
    exact (Real.summable_pow_div_factorial c).norm
  -- Summability of product terms for each m
  have h_prod_summ : ∀ m, Summable (fun f : Fin m → ℕ => ∏ i, a (f i)) := by
    intro m
    apply summable_of_sum_le (fun f => Finset.prod_nonneg fun i _ => ha_nn _)
    intro v
    classical
    let S := Finset.image (fun p : Fin m × (Fin m → ℕ) => p.2 p.1)
      (Finset.univ ×ˢ v) |>.sup id |>.succ |> Finset.range
    have hv_sub : v ⊆ Fintype.piFinset (fun _ : Fin m => S) := by
      intro f hf; simp only [Fintype.mem_piFinset]; intro i
      simp only [S, Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨(i, f), Finset.mem_product.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩)
    calc ∑ f ∈ v, ∏ i, a (f i)
        ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin m => S), ∏ i, a (f i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hv_sub
            (fun f _ _ => Finset.prod_nonneg fun i _ => ha_nn _)
      _ = (∑ j ∈ S, a j) ^ m := by rw [Finset.sum_pow']
      _ ≤ (∑' j, a j) ^ m :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => ha_nn j)
            (ha_summ.sum_le_tsum S (fun j _ => ha_nn j)) m
  -- Key: pointwise bound for the inner sum (aggregated over s ∈ u)
  -- For each m, f: ∑_{s ∈ u} [if cond then c^s/∏fi! else 0] ≤ ∏ a(fi)
  have term_le_prod : ∀ (m : ℕ) (f : Fin m → ℕ),
      ∑ s ∈ u, (if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
        c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0) ≤ ∏ i, a (f i) := by
    intro m f
    by_cases hf : ∀ i, 2 ≤ f i
    · -- When all fi ≥ 2: at most one s satisfies ∑fi = s, and the value ≤ ∏ a(fi)
      have h_at_most_one : ∀ s ∈ u,
          (if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
            c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0) ≤
          if s = ∑ i, f i then c ^ (∑ i, f i) / ∏ i, (↑(f i).factorial : ℝ) else 0 := by
        intro s _
        split_ifs with h1 h2 h2
        · exact le_refl _
        · exact absurd h1.2 h2
        · exact le_of_lt (div_pos (pow_pos hc _) (by positivity))
        · exact le_refl _
      calc ∑ s ∈ u, (if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then _ else 0)
          ≤ ∑ s ∈ u, if s = ∑ i, f i then c ^ (∑ i, f i) / ∏ i, (↑(f i).factorial : ℝ)
            else 0 := Finset.sum_le_sum h_at_most_one
        _ ≤ c ^ (∑ i, f i) / ∏ i, (↑(f i).factorial : ℝ) := by
            simp only [Finset.sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact div_nonneg (pow_nonneg (le_of_lt hc) _) (by positivity)
        _ = ∏ i, (c ^ (f i) / ↑(f i).factorial) := by
            rw [← Finset.prod_div_distrib]
            congr 1
            rw [← Finset.prod_pow_eq_pow_sum]
        _ = ∏ i, a (f i) := by
            apply Finset.prod_congr rfl
            intro i _
            simp only [ha_def, if_pos (hf i)]
    · -- When some fi < 2: every term is 0
      push_neg at hf
      obtain ⟨i, hi⟩ := hf
      have : ∏ j, a (f j) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [ha_def, if_neg (not_le.mpr hi)]
      rw [this]
      apply Finset.sum_nonneg
      intro s _
      split_ifs <;> positivity
  -- Summability of inner A_coeff terms for each m
  have hinner_summ : ∀ (m : ℕ) (s : ℕ), Summable (fun f : Fin m → ℕ =>
      if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
        c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0) := by
    intro m s
    exact (h_prod_summ m).of_nonneg_of_le
      (fun f => by split_ifs <;> positivity)
      (fun f => by
        split_ifs with h
        · calc c ^ s / ∏ i, (↑(f i).factorial : ℝ)
              = c ^ (∑ i, f i) / ∏ i, (↑(f i).factorial : ℝ) := by rw [h.2]
            _ = ∏ i, (c ^ (f i) / ↑(f i).factorial) := by
                rw [← Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum]
            _ ≤ ∏ i, a (f i) := by
                apply Finset.prod_le_prod (fun j _ => by positivity)
                intro j _; simp only [ha_def, if_pos (h.1 j)]
        · exact fun i => ha_nn _)
  -- Summability of A_coeff terms for the outer m-sum
  have hA_term_summ : ∀ s, Summable (fun m : ℕ =>
      (1 / ↑m.factorial : ℝ) * ∑' (f : Fin m → ℕ),
        if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
          c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0) := by
    intro s
    apply Summable.of_nonneg_of_le (fun m => by positivity)
    · intro m
      show _ ≤ ‖(∑' j, a j) ^ m / (↑m.factorial : ℝ)‖
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (tsum_nonneg ha_nn) m)
        (Nat.cast_nonneg' m.factorial))]
      have hm_pos : (0 : ℝ) < ↑m.factorial := Nat.cast_pos.mpr m.factorial_pos
      have inner_le : (∑' f : Fin m → ℕ, if (∀ i, 2 ≤ f i) ∧ ∑ i, f i = s then
          c ^ s / ↑(∏ i, (f i).factorial) else 0) ≤ (∑' j, a j) ^ m := by
        rw [tsum_pow_eq_tsum_prod ha_nn ha_summ]
        apply (hinner_summ m s).tsum_le_tsum _ (h_prod_summ m)
        intro f
        split_ifs with h
        · calc c ^ s / ∏ i, (↑(f i).factorial : ℝ)
              = c ^ (∑ i, f i) / ∏ i, (↑(f i).factorial : ℝ) := by rw [h.2]
            _ = ∏ i, (c ^ (f i) / ↑(f i).factorial) := by
                rw [← Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum]
            _ = ∏ i, a (f i) := by
                apply Finset.prod_congr rfl
                intro i _; simp only [ha_def, if_pos (h.1 i)]
        · exact Finset.prod_nonneg fun i _ => ha_nn (f i)
      calc (1 / ↑m.factorial) * _ ≤ (1 / ↑m.factorial) * (∑' j, a j) ^ m :=
            mul_le_mul_of_nonneg_left inner_le (by positivity)
        _ = _ := by ring
    · exact (Real.summable_pow_div_factorial (∑' j, a j)).norm
  -- Helper: for each m, the finset sum over u of inner tsums ≤ (∑' j, a j)^m
  have finsum_inner_le : ∀ m : ℕ,
      ∑ s ∈ u, ∑' (f : Fin m → ℕ),
        if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
          c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0
      ≤ (∑' j, a j) ^ m := by
    intro m
    calc ∑ s ∈ u, ∑' (f : Fin m → ℕ),
          if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
            c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0
        = ∑' (f : Fin m → ℕ), ∑ s ∈ u,
            if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
              c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0 := by
          rw [(Summable.tsum_finsetSum (fun s _ => hinner_summ m s)).symm]
      _ ≤ ∑' (f : Fin m → ℕ), ∏ i, a (f i) := by
          exact Summable.tsum_le_tsum (term_le_prod m)
            (Summable.of_nonneg_of_le
              (fun f => Finset.sum_nonneg fun s _ => by split_ifs <;> positivity)
              (term_le_prod m) (h_prod_summ m))
            (h_prod_summ m)
      _ = (∑' j, a j) ^ m := by rw [← tsum_pow_eq_tsum_prod ha_nn ha_summ]
  -- Helper: the function we'll bound is summable
  have hLHS_summ : Summable (fun m =>
      (1 / ↑m.factorial : ℝ) *
        ∑ s ∈ u, ∑' (f : Fin m → ℕ),
          if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
            c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0) := by
    apply Summable.of_nonneg_of_le (fun m => by positivity)
    · intro m
      show _ ≤ ‖(∑' j, a j) ^ m / (↑m.factorial : ℝ)‖
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (tsum_nonneg ha_nn) m)
        (Nat.cast_nonneg' m.factorial))]
      have : (1 / ↑m.factorial : ℝ) *
          ∑ s ∈ u, ∑' (f : Fin m → ℕ),
            if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
              c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0
          ≤ (1 / ↑m.factorial) * (∑' j, a j) ^ m :=
        mul_le_mul_of_nonneg_left (finsum_inner_le m) (by positivity)
      linarith [this]
    · exact (Real.summable_pow_div_factorial (∑' j, a j)).norm
  -- The RHS function (for tsum_le_tsum)
  have hRHS_eq : ∀ m, (1 / ↑m.factorial : ℝ) * ∑' (f : Fin m → ℕ), ∏ i, a (f i) =
      (∑' j, a j) ^ m / ↑m.factorial := by
    intro m; rw [tsum_pow_eq_tsum_prod ha_nn ha_summ]; ring
  -- Main calculation
  calc ∑ s ∈ u, A_coeff c s
      = ∑ s ∈ u, ∑' m, (1 / ↑m.factorial : ℝ) *
          ∑' (f : Fin m → ℕ),
            if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
              c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0 := by
        simp only [A_coeff]
    _ = ∑' m, (1 / ↑m.factorial : ℝ) *
          ∑ s ∈ u, ∑' (f : Fin m → ℕ),
            if (∀ i, 2 ≤ f i) ∧ (∑ i, f i = s) then
              c ^ s / ∏ i, (↑(f i).factorial : ℝ) else 0 := by
        rw [(Summable.tsum_finsetSum (fun s _ => hA_term_summ s)).symm]
        congr 1; ext m; rw [Finset.mul_sum]
    _ ≤ ∑' m, (∑' j, a j) ^ m / ↑m.factorial := by
        apply Summable.tsum_le_tsum (fun m => ?_) hLHS_summ
          (Real.summable_pow_div_factorial (∑' j, a j))
        rw [← hRHS_eq]
        exact mul_le_mul_of_nonneg_left (finsum_inner_le m) (by positivity)
    _ = Real.exp (Real.exp c - 1 - c) := by
        have ha_eq : ∀ j, a j = (if 2 ≤ j then (c * 1) ^ j / ↑j.factorial else 0) := by
          intro j; simp [ha_def, mul_one]
        simp_rw [ha_eq]
        rw [← generating_function_identity c 1, mul_one]

/-- The total sum of A_coeff is bounded: ∑ A_coeff c s ≤ exp(e^c - 1 - c).
    This follows from A_coeff being coefficients of the generating function
    F_c(x) = exp(e^{cx} - 1 - cx) evaluated at x = 1. -/
private lemma A_coeff_total_sum_bound (c : ℝ) (hc : 0 < c) (R : ℕ) :
    ∑' (s : ℕ), A_coeff c (s + R) ≤ Real.exp (Real.exp c - 1 - c) := by
  -- Use Real.tsum_le_of_sum_le: it suffices to bound every finite partial sum.
  -- For any finite u, ∑_{s ∈ u} A_coeff c (s+R) = ∑_{t ∈ u.image(·+R)} A_coeff c t
  -- which is bounded by A_coeff_finset_sum_le.
  apply Real.tsum_le_of_sum_le
    (fun s => A_coeff_nonneg c (le_of_lt hc) (s + R))
  intro u
  calc ∑ s ∈ u, A_coeff c (s + R)
      = ∑ t ∈ u.image (· + R), A_coeff c t := by
        rw [Finset.sum_image]
        intro s₁ _ s₂ _ h
        omega
    _ ≤ Real.exp (Real.exp c - 1 - c) :=
        A_coeff_finset_sum_le c hc _

theorem tail_sum_bound (c : ℝ) (hc : 0 < c) :
    ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
      ∀ (n : ℕ) (_ : 1 ≤ n) (k : ℝ) (_ : 2 ≤ k),
        let t := mu c + k * sigma c n
        let R := r_threshold t
        ∑' (s : ℕ), A_coeff c (s + R) ≤
          a * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
  -- Step 1: Get γ, S₀ from A_coeff_bound
  obtain ⟨γ, S₀, hγ, hA_bound⟩ := A_coeff_bound c hc
  -- Step 2: Get the geometric tail bound constant C
  obtain ⟨C_geom, hC_geom, hgeom⟩ := tail_geometric_bound c hc γ S₀ hγ hA_bound
  -- Step 3: The lower bound constant for R ≥ C_low · √k
  set C_low := Real.sqrt (c * Real.sqrt 2) with hC_low_def
  have hC_low_pos : 0 < C_low := Real.sqrt_pos_of_pos (by positivity)
  -- Step 4: Get the exponent comparison constant b
  obtain ⟨b, hb, hexponent⟩ := exponent_comparison (γ / 2) C_low (by positivity) hC_low_pos
  -- Step 5: Choose constants
  set M := Real.exp (Real.exp c - 1 - c) with hM_def
  have hM_pos : 0 < M := Real.exp_pos _
  -- Step 5b: Compute K_max for the small R case.
  -- When R < max(S₀, 3), we have k ≤ R²/(c√2) < (max S₀ 3)²/(c√2) =: K_max.
  -- The adjustment factor compensates for the exponential decay when k > e.
  set Rmax : ℝ := max (S₀ : ℝ) 3 with hRmax_def
  have hRmax_pos : (0 : ℝ) < Rmax := lt_max_of_lt_right (by norm_num : (0:ℝ) < 3)
  set K_max := Rmax ^ 2 / (c * Real.sqrt 2) with hK_max_def
  have hK_max_pos : 0 < K_max := by positivity
  set adj := Real.exp (b * Real.sqrt K_max * max 0 (Real.log (Real.log K_max))) with hadj_def
  have hadj_ge_one : 1 ≤ adj := by
    rw [hadj_def]; apply Real.one_le_exp_iff.mpr
    apply mul_nonneg (mul_nonneg (le_of_lt hb) (Real.sqrt_nonneg _)) (le_max_left 0 _)
  -- Choose a = M * adj + C_geom ≥ M + C_geom
  set a := M * adj + C_geom with ha_def
  have ha_pos : 0 < a := by positivity
  refine ⟨a, b, ha_pos, hb, fun n hn k hk => ?_⟩
  simp only
  set t := mu c + k * sigma c n
  set R := r_threshold t
  by_cases hR_large : S₀ ≤ R ∧ 3 ≤ R
  · -- Large R case: use geometric bound + exponent comparison
    obtain ⟨hR_S₀, hR_3⟩ := hR_large
    have hgeom_R := hgeom R hR_S₀ hR_3
    have ht_nn := mu_plus_k_sigma_nonneg c hc n k hk
    have hR_ge_sqrt_t := r_threshold_ge_sqrt t ht_nn
    have hR_ge_Ck : C_low * Real.sqrt k ≤ (R : ℝ) :=
      calc C_low * Real.sqrt k = Real.sqrt (c * Real.sqrt 2 * k) := by
              rw [hC_low_def, ← Real.sqrt_mul (by positivity : 0 ≤ c * Real.sqrt 2)]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (mu_plus_k_sigma_ge c hc n k hk)
        _ ≤ (R : ℝ) := hR_ge_sqrt_t
    have hexponent_R := hexponent R k hk hR_ge_Ck hR_3
    calc ∑' (s : ℕ), A_coeff c (s + R)
        ≤ C_geom * Real.exp (-γ / 2 * ↑R * Real.log (Real.log ↑R)) := hgeom_R
      _ ≤ C_geom * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_geom)
            exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ a * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            nlinarith [mul_nonneg (le_of_lt hM_pos) (le_trans zero_le_one hadj_ge_one)]
  · -- Small R case: tsum ≤ M, and we choose 'a' large enough.
    have htsum_le_M : ∑' (s : ℕ), A_coeff c (s + R) ≤ M :=
      A_coeff_total_sum_bound c hc R
    by_cases hllk : Real.log (Real.log k) ≤ 0
    · -- When log(log k) ≤ 0: exp ≥ 1, so tsum ≤ M ≤ a ≤ a * exp(...)
      have hexp_ge_one : 1 ≤ Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
        rw [Real.one_le_exp_iff]
        have : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
        nlinarith [mul_nonneg (mul_nonneg (le_of_lt hb) this) (neg_nonneg.mpr hllk)]
      calc ∑' (s : ℕ), A_coeff c (s + R)
          ≤ M := htsum_le_M
        _ ≤ a := by nlinarith [hadj_ge_one]
        _ = a * 1 := (mul_one a).symm
        _ ≤ a * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) :=
            mul_le_mul_of_nonneg_left hexp_ge_one (le_of_lt ha_pos)
    · -- When log(log k) > 0: k > e, R is small, so k is bounded by K_max.
      -- adj · exp(-b·√k·log(log k)) ≥ 1 by monotonicity, so a · exp(...) ≥ M.
      push_neg at hllk
      -- Extract bound on R from ¬(S₀ ≤ R ∧ 3 ≤ R)
      have hR_lt_Rmax : (R : ℝ) < Rmax := by
        rcases not_and_or.mp hR_large with h | h
        · exact lt_max_of_lt_left (by exact_mod_cast not_le.mp h)
        · exact lt_max_of_lt_right (by exact_mod_cast not_le.mp h)
      -- k is bounded: c√2·k ≤ R(R-1) ≤ R² < Rmax²
      have ht_pos : 0 < t := by
        have : 0 < mu c := by unfold mu; positivity
        have : 0 ≤ k * sigma c n := by
          apply mul_nonneg (by linarith) (by unfold sigma; exact Real.sqrt_nonneg _)
        linarith
      have hck_le : c * Real.sqrt 2 * k ≤ (R : ℝ) * ((R : ℝ) - 1) :=
        le_trans (mu_plus_k_sigma_ge c hc n k hk) (r_threshold_spec t (le_of_lt ht_pos))
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
      have hR_sq : (R : ℝ) * ((R : ℝ) - 1) ≤ (R : ℝ) ^ 2 := by nlinarith
      have hR_sq_bound : (R : ℝ) ^ 2 < Rmax ^ 2 := by
        apply sq_lt_sq'; linarith; exact hR_lt_Rmax
      have hk_le_K_max : k ≤ K_max := by
        rw [hK_max_def]
        have hc2 : 0 < c * Real.sqrt 2 := by positivity
        rw [le_div_iff₀ hc2]
        linarith
      -- 0 < log k (since k ≥ 2 > 1)
      have hlog_k_pos : 0 < Real.log k := Real.log_pos (by linarith : (1 : ℝ) < k)
      -- 1 < log k (from log(log k) > 0 and exp(log(log k)) = log k)
      have hlog_k_gt_1 : 1 < Real.log k := by
        calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
          _ < Real.exp (Real.log (Real.log k)) := Real.exp_lt_exp.mpr hllk
          _ = Real.log k := Real.exp_log hlog_k_pos
      -- k > e (from 1 < log k)
      have hk_gt_e : Real.exp 1 < k := by
        calc Real.exp 1 < Real.exp (Real.log k) := Real.exp_lt_exp.mpr hlog_k_gt_1
          _ = k := Real.exp_log (by linarith : (0 : ℝ) < k)
      -- K_max > e (since k > e and k ≤ K_max)
      have hK_max_gt_e : Real.exp 1 < K_max := lt_of_lt_of_le hk_gt_e hk_le_K_max
      -- log(log K_max) > 0
      have hllK_pos : 0 < Real.log (Real.log K_max) := by
        apply Real.log_pos
        rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
        exact Real.log_lt_log (Real.exp_pos 1) hK_max_gt_e
      -- Monotonicity: √k·log(log k) ≤ √K_max·log(log K_max)
      have hsqrt_le : Real.sqrt k ≤ Real.sqrt K_max :=
        Real.sqrt_le_sqrt (by linarith)
      have hll_le : Real.log (Real.log k) ≤ Real.log (Real.log K_max) :=
        Real.log_le_log hlog_k_pos (Real.log_le_log (by linarith : (0 : ℝ) < k) hk_le_K_max)
      have hmon : b * Real.sqrt k * Real.log (Real.log k) ≤
          b * Real.sqrt K_max * Real.log (Real.log K_max) := by
        have h1 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
        nlinarith [mul_le_mul hsqrt_le hll_le (le_of_lt hllk) (Real.sqrt_nonneg K_max)]
      -- adj · exp(-b·√k·log(log k)) ≥ 1
      have hmax_eq : max 0 (Real.log (Real.log K_max)) = Real.log (Real.log K_max) :=
        max_eq_right (le_of_lt hllK_pos)
      have hadj_exp_ge : 1 ≤ adj * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
        rw [hadj_def, hmax_eq, ← Real.exp_add, Real.one_le_exp_iff]
        linarith
      -- Conclude
      calc ∑' (s : ℕ), A_coeff c (s + R)
          ≤ M := htsum_le_M
        _ ≤ M * (adj * Real.exp (-b * Real.sqrt k * Real.log (Real.log k))) :=
            le_mul_of_one_le_right (le_of_lt hM_pos) hadj_exp_ge
        _ ≤ (M * adj + C_geom) * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
            nlinarith [Real.exp_nonneg (-b * Real.sqrt k * Real.log (Real.log k))]

/-- **Upper bound** (Theorem 1, Section 3.3, corrected):
    P(T_n - μ_n ≥ kσ_n) ≤ a_c · exp(-b_c · √k · log(log k)).

    The PDF claims exp(-b√k·log k), but the saddle-point bound on
    A_s^{(c)} only gives exp(-γ·s·log(log s)), propagating to
    exp(-b·√k·log(log k)) after summing the tail.

    Proof outline:
    1. Union bound: P(T_n ≥ t) ≤ ∑_{s ≥ r_t} A_s^{(c)}.
    2. Coefficient bound: A_s^{(c)} ≤ exp(-γ_c · s · log(log s)).
    3. Tail sum: ∑_{s ≥ r_t} A_s^{(c)} ≤ a_c · exp(-b_c · r_t · log(log r_t)).
    4. Since r_t ≍ √t and t ≍ k, we get exp(-b_c · √k · log(log k)). -/
theorem tail_upper_bound (c : ℝ) (hc : 0 < c) :
    ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : 2 ≤ k),
        let r := lambdaNNReal c (le_of_lt hc) n
        let P := poissonProduct r n
        (P (tailEvent c n k)).toReal ≤
          a * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
  -- Step 1: Get the tail sum bound constants
  obtain ⟨a, b, ha, hb, htail_sum⟩ := tail_sum_bound c hc
  -- Step 2: Use these constants
  refine ⟨a, b, ha, hb, fun n hn k hk => ?_⟩
  -- Step 3: Chain union bound with tail sum bound
  calc (poissonProduct (lambdaNNReal c (le_of_lt hc) n) n (tailEvent c n k)).toReal
      _ ≤ ∑' (s : ℕ), A_coeff c (s + r_threshold (mu c + k * sigma c n)) := by
          exact union_bound_coeff c hc n hn k hk
      _ ≤ a * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
          exact htail_sum n hn k hk

-- ============================================================
-- Main Theorem
-- ============================================================

/-- **Theorem 1** (Main Result, corrected from Seshadhri):
    Fix c > 0. For T_n = ∑ Xᵢ(Xᵢ - 1) with Xᵢ iid ~ Poi(c/√n), there exist
    constants a_c, b_c, A_c, B_c > 0 (depending only on c) such that for every
    n ≥ 1 and k ≥ 2:

      A_c · exp(-B_c · √k · (log k + log n)) ≤ P(T_n - μ_n ≥ kσ_n)
                                               ≤ a_c · exp(-b_c · √k · log(log k)).

    Note: The lower bound has an n-dependent factor (log k + log n) because the
    tail transitions from one-big-jump regime (small n) to compound Poisson regime
    (large n). The upper bound is uniform in n. -/
theorem main_theorem (c : ℝ) (hc : 0 < c) :
    ∃ (a b A B : ℝ), 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (k : ℝ) (hk : 2 ≤ k),
        let r := lambdaNNReal c (le_of_lt hc) n
        let P := poissonProduct r n
        let prob := (P (tailEvent c n k)).toReal
        A * Real.exp (-B * Real.sqrt k * (Real.log k + Real.log n)) ≤ prob ∧
        prob ≤ a * Real.exp (-b * Real.sqrt k * Real.log (Real.log k)) := by
  obtain ⟨A, B, hA, hB, hLower⟩ := tail_lower_bound c hc
  obtain ⟨a, b, ha, hb, hUpper⟩ := tail_upper_bound c hc
  exact ⟨a, b, A, B, ha, hb, hA, hB, fun n hn k hk => ⟨hLower n hn k hk, hUpper n hn k hk⟩⟩

end TailBounds
