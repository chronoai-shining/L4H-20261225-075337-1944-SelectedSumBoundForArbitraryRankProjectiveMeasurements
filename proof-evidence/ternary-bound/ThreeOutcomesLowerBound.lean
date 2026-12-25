import TernaryHighMoments

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

namespace TernarySelected

theorem averagePower_eq_traceMoment {k d : Nat} {P : dfKUMTuple k 3 d} (hP : dfKUMPVM P)
    (t : Nat) : averagePower hP t = (traceMoment P t).re / (d : ℝ) := by
  rw [averagePower_eq_trace_average]
  simp only [traceMoment, uniformMean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, smul_eq_mul]
  have selected (j : Fin k → Fin 3) : selection P j = centered P j := (centered_eq_sum_single P j).symm
  simp only [selected]
  have scalar : ((3 : ℂ) ^ k)⁻¹ = ((((3 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by norm_num [Complex.ofReal_inv, Complex.ofReal_pow]
  rw [scalar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  rw [mul_inv_rev, div_eq_mul_inv]
  ring

theorem three_outcomes_lower_bound {k d : Nat} (hk : 2 ≤ k) (hd : 0 < d)
    {P : dfKUMTuple k 3 d} (hP : dfKUMPVM P) :
    ∃ lam, dfKUMLargestRoot k 3 lam ∧ dfKUMSelectedSumLowerBound P lam := by
  have dpos : 0 < (d : ℝ) := by positivity
  let avgCorrection : ℝ := (correction P).re / (d : ℝ)
  apply ternary_lower_bound_from_moments hk hd hP avgCorrection
    (div_nonneg (correction_real_nonnegative P hP) dpos.le)
  · rw [averagePower_eq_traceMoment, traceMoment_one P hP.1.2, Complex.zero_re, zero_div]
  · rw [averagePower_eq_traceMoment, traceMoment_two P hP.1.2 hP.2.1]
    have eq : (2 * (k : ℂ) * (d : ℂ)).re = 2 * (k : ℝ) * (d : ℝ) := by
      exact_mod_cast (show (2 * k * d : Nat) = 2 * k * d by rfl)
    rw [eq, mul_div_cancel_right₀ _ dpos.ne']
  · rw [averagePower_eq_traceMoment, traceMoment_three P hP.1.2 hP.2.1]
    have eq : (2 * (k : ℂ) * (d : ℂ)).re = 2 * (k : ℝ) * (d : ℝ) := by
      exact_mod_cast (show (2 * k * d : Nat) = 2 * k * d by rfl)
    rw [eq, mul_div_cancel_right₀ _ dpos.ne']
  · rw [averagePower_eq_traceMoment, traceMoment_four P hP.1.2 hP.2.1, Complex.add_re]
    have base : (6 * (k : ℂ) ^ 2 * (d : ℂ)).re = 6 * (k : ℝ) ^ 2 * (d : ℝ) := by
      rw [show 6 * (k : ℂ) ^ 2 * (d : ℂ) = ((6 * k ^ 2 * d : Nat) : ℂ) by push_cast; ring,
        Complex.natCast_re]
      push_cast
      ring
    have defect : (2 * correction P).re = 2 * (correction P).re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [base, defect, add_div, mul_div_cancel_right₀ _ dpos.ne', mul_div_assoc]
  · rw [averagePower_eq_traceMoment, traceMoment_five P hP.1.2 hP.2.1, Complex.add_re]
    have base : (10 * (k : ℂ) ^ 2 * (d : ℂ)).re = 10 * (k : ℝ) ^ 2 * (d : ℝ) := by
      rw [show 10 * (k : ℂ) ^ 2 * (d : ℂ) = ((10 * k ^ 2 * d : Nat) : ℂ) by push_cast; ring,
        Complex.natCast_re]
      push_cast
      ring
    have defect : (10 * correction P).re = 10 * (correction P).re := by
      rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [base, defect, add_div, mul_div_cancel_right₀ _ dpos.ne', mul_div_assoc]

end TernarySelected
