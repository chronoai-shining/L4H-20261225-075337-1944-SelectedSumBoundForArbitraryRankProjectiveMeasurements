import TernaryCorrection

open scoped BigOperators

namespace TernarySelected

private theorem trace_mul_two {d : Nat} (A : Mat d) : (A * (2 : Mat d)).trace = 2 * A.trace := by
  have map_two : algebraMap ℂ (Mat d) (2 : ℂ) = (2 : Mat d) := by
    simpa only [Nat.cast_ofNat] using map_natCast (algebraMap ℂ (Mat d)) 2
  rw [← map_two, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]


private theorem single_fourth_trace {d : Nat} (P : Fin 3 → Mat d)
    (complete : ∑ a, P a = 1) (idem : ∀ a, P a * P a = P a) :
    uniformMean (fun a => (single P a ^ 4).trace) = 6 * (d : ℂ) := by
  rw [uniformMean_trace, (single_power_means P complete idem).2.2.1]
  simpa only [Nat.cast_ofNat] using trace_natCast d 6

private theorem single_fifth_trace {d : Nat} (P : Fin 3 → Mat d)
    (complete : ∑ a, P a = 1) (idem : ∀ a, P a * P a = P a) :
    uniformMean (fun a => (single P a ^ 5).trace) = 10 * (d : ℂ) := by
  rw [uniformMean_trace, (single_power_means P complete idem).2.2.2]
  simpa only [Nat.cast_ofNat] using trace_natCast d 10

theorem traceMoment_four {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (idem : ∀ i a, P i a * P i a = P i a) :
    traceMoment P 4 = 6 * (k : ℂ) ^ 2 * d + 2 * correction P := by
  induction k with
  | zero => simp [traceMoment, selection, uniformMean_const, correction]
  | succ k ih =>
    let tail : dfKUMTuple k 3 d := fun i => P i.succ
    have tailComplete (i : Fin k) : ∑ a, tail i a = 1 := complete i.succ
    have tailIdem (i : Fin k) (a : Fin 3) : tail i a * tail i a = tail i a := idem i.succ a
    rw [correction_succ, traceMoment, uniformMean_split]
    simp_rw [selected_cons]
    rw [show (fun i : Fin k => P i.succ) = tail by rfl]
    simp_rw [trace_add_pow_four, uniformMean_add, uniformMean_nsmul]
    simp only [uniformMean_const]
    rw [averaged_cross_two tail tailComplete (P 0)]
    simp only [uniformMean_product_trace, selection_mean tail tailComplete,
      selection_square_mean tail tailComplete tailIdem, single_mean (P 0) (complete 0),
      (single_power_means (P 0) (complete 0) (idem 0)).1,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, smul_zero, add_zero,
      single_fourth_trace (P 0) (complete 0) (idem 0), nsmul_eq_mul, Nat.cast_ofNat]
    change traceMoment tail 4 + 4 * (((2 * k : Nat) : Mat d) * 2).trace +
      2 * (∑ i, cross (tail i) (P 0)) + 6 * d =
      6 * ((k + 1 : Nat) : ℂ) ^ 2 * d + 2 * (correction tail + newCorrection tail (P 0))
    rw [ih tail tailComplete tailIdem, trace_mul_two, trace_natCast]
    unfold newCorrection
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem traceMoment_five {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (idem : ∀ i a, P i a * P i a = P i a) :
    traceMoment P 5 = 10 * (k : ℂ) ^ 2 * d + 10 * correction P := by
  induction k with
  | zero => simp [traceMoment, selection, uniformMean_const, correction]
  | succ k ih =>
    let tail : dfKUMTuple k 3 d := fun i => P i.succ
    have tailComplete (i : Fin k) : ∑ a, tail i a = 1 := complete i.succ
    have tailIdem (i : Fin k) (a : Fin 3) : tail i a * tail i a = tail i a := idem i.succ a
    rw [correction_succ, traceMoment, uniformMean_split]
    simp_rw [selected_cons]
    rw [show (fun i : Fin k => P i.succ) = tail by rfl]
    simp_rw [trace_add_pow_five, uniformMean_add, uniformMean_nsmul]
    simp only [uniformMean_const]
    rw [averaged_cross_three_left tail tailComplete tailIdem (P 0),
      averaged_cross_three_right tail tailComplete (P 0) (complete 0) (idem 0)]
    simp only [uniformMean_product_trace, selection_mean tail tailComplete,
      selection_square_mean tail tailComplete tailIdem, single_mean (P 0) (complete 0),
      (single_power_means (P 0) (complete 0) (idem 0)).1,
      (single_power_means (P 0) (complete 0) (idem 0)).2.1,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, smul_zero, add_zero,
      single_fifth_trace (P 0) (complete 0) (idem 0), nsmul_eq_mul, Nat.cast_ofNat]
    rw [trace_mul_two, trace_mul_two, trace_natCast, ← uniformMean_trace]
    change traceMoment tail 5 + 5 * (2 * traceMoment tail 3) +
      5 * (∑ i, cross (tail i) (P 0)) + 5 * (2 * (((2 * k : Nat) : ℂ) * d)) +
      5 * (∑ i, cross (tail i) (P 0)) + 10 * d =
      10 * ((k + 1 : Nat) : ℂ) ^ 2 * d + 10 * (correction tail + newCorrection tail (P 0))
    rw [ih tail tailComplete tailIdem, traceMoment_three tail tailComplete tailIdem]
    unfold newCorrection
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end TernarySelected
