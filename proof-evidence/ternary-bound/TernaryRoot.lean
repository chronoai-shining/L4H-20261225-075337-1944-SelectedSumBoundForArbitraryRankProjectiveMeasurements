import MeasurementTarget
import TernaryScalar

namespace TernarySelected

private theorem evaluate_mu_three {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    (dfKUMMu k 3).eval (x : ℂ) =
      (((3 * x - (k : ℝ)) ^ 3 - 3 * (k : ℝ) * (3 * x - (k : ℝ)) -
        2 * (k : ℝ)) / 27 : ℝ) := by
  have htwoNat : k.choose 2 * 2 = k * (k - 1) := by
    simpa using Nat.choose_succ_right_eq k 1
  have hthreeNat : k.choose 3 * 3 = k.choose 2 * (k - 2) :=
    Nat.choose_succ_right_eq k 2
  have htwo : (k.choose 2 : ℂ) * 2 = (k : ℂ) * ((k : ℂ) - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub (show 1 ≤ k by omega)]
      using congrArg (fun x : Nat => (x : ℂ)) htwoNat
  have hthree : (k.choose 3 : ℂ) * 3 = (k.choose 2 : ℂ) * ((k : ℂ) - 2) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk]
      using congrArg (fun x : Nat => (x : ℂ)) hthreeNat
  unfold dfKUMMu
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_ofNat]
  have extend : ∑ i ∈ Finset.range (min k 3 + 1),
      ((-1 : ℂ) ^ i * (i.factorial : ℂ) * (k.choose i : ℂ) *
        ((3 : Nat).choose i : ℂ) / (3 : ℂ) ^ i) * (x : ℂ) ^ (3 - i) =
      ∑ i ∈ Finset.range 4,
      ((-1 : ℂ) ^ i * (i.factorial : ℂ) * (k.choose i : ℂ) *
        ((3 : Nat).choose i : ℂ) / (3 : ℂ) ^ i) * (x : ℂ) ^ (3 - i) := by
    apply Finset.sum_subset (Finset.range_mono (by have h := min_le_right k 3; omega))
    intro i _ absent
    have outside : k < i := by
      simp only [Finset.mem_range] at *
      omega
    simp [Nat.choose_eq_zero_of_lt outside]
  rw [extend]
  norm_num [Finset.sum_range_succ]
  linear_combination ((x : ℂ) / 3 - ((k : ℂ) - 2) / 27) * htwo - (2/27 : ℂ) * hthree

theorem ternary_largest_root {k : Nat} (hk : 2 ≤ k) :
    ∃ L : ℝ, Real.sqrt (3 * (k : ℝ)) ≤ L ∧ L ^ 3 - 3 * k * L - 2 * k = 0 ∧
      dfKUMLargestRoot k 3 (((k : ℝ) + L) / 3) := by
  obtain ⟨L, hlarge, hzero⟩ := exists_large_root (k : ℝ) (by positivity)
  have largest := largest_root (k : ℝ) (by positivity) L hlarge hzero
  refine ⟨L, hlarge, hzero, ?_, ?_⟩
  · change (dfKUMMu k 3).eval _ = 0
    rw [evaluate_mu_three hk, Complex.ofReal_eq_zero]
    have id : 3 * (((k : ℝ) + L) / 3) - k = L := by ring
    rw [id, hzero, zero_div]
  · intro x hx
    change (dfKUMMu k 3).eval (x : ℂ) = 0 at hx
    rw [evaluate_mu_three hk, Complex.ofReal_eq_zero, div_eq_zero_iff] at hx
    have cubic : 3 * x - (k : ℝ) ∈ {y : ℝ | y ^ 3 - 3 * (k : ℝ) * y - 2 * (k : ℝ) = 0} :=
      hx.resolve_right (by norm_num)
    have b := largest.2 cubic
    linarith

end TernarySelected
