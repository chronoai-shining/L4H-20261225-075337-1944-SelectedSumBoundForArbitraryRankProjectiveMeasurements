import Dichotomic

namespace MeasurementBinary

private theorem evaluate_mu_two {k : Nat} (hk : 2 ≤ k) (x : ℝ) :
    (dfKUMMu k 2).eval (x : ℂ) =
      ((x ^ 2 - (k : ℝ) * x + (k : ℝ) * ((k : ℝ) - 1) / 4 : ℝ) : ℂ) := by
  have natIdentity : k.choose 2 * 2 = k * (k - 1) := by
    simpa using Nat.choose_succ_right_eq k 1
  have chooseIdentity : (k.choose 2 : ℂ) * 2 = (k : ℂ) * ((k : ℂ) - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (show 1 ≤ k by omega)] using
      congrArg (fun a : ℕ => (a : ℂ)) natIdentity
  unfold dfKUMMu
  rw [min_eq_right hk, Polynomial.eval_finsetSum]
  rw [show 2 + 1 = 3 by decide]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  linear_combination chooseIdentity / 4

theorem dichotomic_root {k : Nat} (hk : 2 ≤ k) :
    dfKUMLargestRoot k 2 (((k : ℝ) + Real.sqrt k) / 2) := by
  have hs : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  have hs0 := Real.sqrt_nonneg (k : ℝ)
  constructor
  · change (dfKUMMu k 2).eval _ = 0
    rw [evaluate_mu_two hk, Complex.ofReal_eq_zero]
    nlinarith
  · intro y hy
    change (dfKUMMu k 2).eval (y : ℂ) = 0 at hy
    rw [evaluate_mu_two hk, Complex.ofReal_eq_zero] at hy
    have sq : (2 * y - k) ^ 2 = (k : ℝ) := by nlinarith
    by_contra! above
    have lower : Real.sqrt (k : ℝ) < 2 * y - k := by linarith
    have squares : Real.sqrt (k : ℝ) ^ 2 < (2 * y - k) ^ 2 := sq_lt_sq' (by linarith) lower
    rw [hs, sq] at squares
    exact (lt_irrefl (k : ℝ)) squares

theorem dichotomic_lower_bound_on_target {k : Nat} (hk : 2 ≤ k) :
    ∃ lam : ℝ, dfKUMLargestRoot k 2 lam ∧
      ∀ d : Nat, 0 < d → ∀ P : dfKUMTuple k 2 d, dfKUMPVM P →
        dfKUMSelectedSumLowerBound P lam :=
  ⟨((k : ℝ) + Real.sqrt k) / 2, dichotomic_root hk,
    fun _ hd P hP => dichotomic_bound hd P hP⟩

end MeasurementBinary
