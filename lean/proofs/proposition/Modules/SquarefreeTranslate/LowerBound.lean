import SquarefreeTranslate.Divisibility

open Filter

namespace SquarefreeTranslate

private theorem chebyshev_linear_lower :
    ∃ X : ℝ, 4 ≤ X ∧ ∀ x ≥ X, x / 4 ≤ Chebyshev.theta x := by
  have hsmall := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).bound
    (show (0 : ℝ) < 1/100 by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hsmall
  refine ⟨max X 4, le_max_right _ _, fun x hx => ?_⟩
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hlog (z : ℝ) (hz : x ≤ z) : Real.log z ≤ (1/100) * √z := by
    have hz1 : 1 ≤ z := by linarith
    have hb := hX z ((le_max_left _ _).trans (hx.trans hz))
    rw [Real.sqrt_eq_rpow]
    have hpow := Real.rpow_nonneg (show 0 ≤ z by linarith) (1/2 : ℝ)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hz1),
      abs_of_nonneg hpow] using hb
  have hsqr : (√x)^2 = x := Real.sq_sqrt (by linarith)
  have hmul : 2 * √x * Real.log x ≤ x / 50 := by
    have h := mul_le_mul_of_nonneg_left (hlog x le_rfl) (Real.sqrt_nonneg x)
    nlinarith
  have hplus : Real.log (x + 2) ≤ x / 100 := by
    have hs : √(x + 2) ≤ x := by
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith [hlog (x + 2) (by linarith)]
  have hlead : (x - 1) / 2 ≤ (x - 1) * Real.log 2 := by
    have hlog2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ x - 1 by linarith)]
  have htheta := Chebyshev.theta_ge' (x := x) (by linarith)
  linarith

theorem eventual_exp_lower_bound :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ t, Admissible n t →
      Real.exp ((n : ℝ) ^ (1/8 : ℝ)) < (t : ℝ) := by
  obtain ⟨X, hX, htheta⟩ := chebyshev_linear_lower
  have hY : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hY.eventually_ge_atTop (max X 16))
  refine ⟨max N 1, le_max_right _ _, fun n hn t ht => ?_⟩
  let y := (n : ℝ) ^ (1/8 : ℝ)
  have hy : max X 16 ≤ y := hN n ((le_max_left _ _).trans hn)
  have hy16 : 16 ≤ y := (le_max_right _ _).trans hy
  have hy8 : y^8 = (n : ℝ) := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  let x := ⌈4 * y⌉₊
  have hxlo : 4 * y ≤ (x : ℝ) := Nat.le_ceil _
  have hxhi : (x : ℝ) ≤ 5 * y :=
    (Nat.ceil_lt_add_one (show 0 ≤ 4 * y by linarith)).le.trans (by linarith)
  have hpow : 25 * x^4 ≤ n := by
    have hy4 : (16 : ℝ)^4 ≤ y^4 := pow_le_pow_left₀ (by norm_num) hy16 _
    have hy4pos : 0 ≤ y^4 := by positivity
    have hx4 := pow_le_pow_left₀ (Nat.cast_nonneg x) hxhi 4
    have hlast := mul_le_mul_of_nonneg_right (show (15625 : ℝ) ≤ y^4 by norm_num at hy4 ⊢; linarith) hy4pos
    have hreal : (25 : ℝ) * (x : ℝ)^4 ≤ n := by
      rw [← hy8]
      calc
        _ ≤ 25 * (5 * y)^4 := mul_le_mul_of_nonneg_left hx4 (by norm_num)
        _ = 15625 * y^4 := by ring
        _ ≤ y^4 * y^4 := hlast
        _ = y^8 := by ring
    exact_mod_cast hreal
  have hdiv := primorial_square_dvd_of_admissible ht hpow
  have hp := primorial_pos x
  have hple : (primorial x)^2 ≤ t := Nat.le_of_dvd ht.1 hdiv
  have hth := htheta x (show X ≤ (x : ℝ) by
    have h := (le_max_left X (16 : ℝ)).trans hy
    linarith)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hth
  have hlog : y < Real.log ((primorial x : ℝ)^2) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (pow_pos (by exact_mod_cast hp) _)] at hexp
  exact hexp.trans_le (by exact_mod_cast hple)

end SquarefreeTranslate
