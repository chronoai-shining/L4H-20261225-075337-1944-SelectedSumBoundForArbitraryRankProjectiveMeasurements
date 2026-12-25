import TernarySelectedAverages

open scoped BigOperators

namespace TernarySelected

noncomputable def cross {d : Nat} (P Q : Fin 3 → Mat d) : ℂ :=
  uniformMean (fun a => uniformMean (fun b =>
    (single P a * single Q b * single P a * single Q b).trace))

noncomputable def newCorrection {k d : Nat} (P : dfKUMTuple k 3 d) (Q : Fin 3 → Mat d) : ℂ :=
  ∑ i, (cross (P i) Q + 2 * (d : ℂ))

theorem averaged_cross_two {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (Q : Fin 3 → Mat d) :
    uniformMean (fun j => uniformMean (fun b =>
      (selection P j * (single Q b * (selection P j * single Q b))).trace)) =
        ∑ i, cross (P i) Q := by
  simp only [← Matrix.mul_assoc]
  rw [uniformMean_comm]
  have inside (b : Fin 3) :
      uniformMean (fun j => (selection P j * single Q b * selection P j * single Q b).trace) =
        ∑ i, uniformMean (fun a => (single (P i) a * single Q b * single (P i) a * single Q b).trace) := by
    rw [uniformMean_trace, selection_cross_two_mean P complete, Matrix.trace_sum]
    simp_rw [uniformMean_trace]
  simp_rw [inside]
  rw [uniformMean_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold cross
  rw [uniformMean_comm]

theorem averaged_cross_three_left {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (idem : ∀ i a, P i a * P i a = P i a)
    (Q : Fin 3 → Mat d) :
    uniformMean (fun j => uniformMean (fun b =>
      (selection P j ^ 2 * (single Q b * (selection P j * single Q b))).trace)) =
        ∑ i, cross (P i) Q := by
  simp only [← Matrix.mul_assoc]
  rw [uniformMean_comm]
  have inside (b : Fin 3) :
      uniformMean (fun j => (selection P j ^ 2 * single Q b * selection P j * single Q b).trace) =
        ∑ i, uniformMean (fun a =>
          (single (P i) a ^ 2 * single Q b * single (P i) a * single Q b).trace) := by
    rw [uniformMean_trace, selection_cross_three_mean P complete, Matrix.trace_sum]
    simp_rw [uniformMean_trace]
  simp_rw [inside]
  rw [uniformMean_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold cross
  rw [uniformMean_comm]
  simp_rw [single_square (P i) (idem i)]
  have expand (a b : Fin 3) :
      (single (P i) a + 2) * single Q b * single (P i) a * single Q b =
        single (P i) a * single Q b * single (P i) a * single Q b +
          (2 * single Q b) * single (P i) a * single Q b := by noncomm_ring
  have disappears (b : Fin 3) :
      uniformMean (fun a => ((2 * single Q b) * single (P i) a * single Q b).trace) = 0 := by
    rw [uniformMean_trace, uniformMean_right, uniformMean_left, single_mean (P i) (complete i),
      Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  simp_rw [expand, Matrix.trace_add, uniformMean_add]
  rw [add_eq_left, uniformMean_comm]
  simp_rw [disappears]
  exact uniformMean_const (ι := Fin 3) (0 : ℂ)

theorem averaged_cross_three_right {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (Q : Fin 3 → Mat d)
    (completeQ : ∑ a, Q a = 1) (idem : ∀ b, Q b * Q b = Q b) :
    uniformMean (fun j => uniformMean (fun b =>
      (selection P j * (single Q b * (selection P j * single Q b ^ 2))).trace)) =
        ∑ i, cross (P i) Q := by
  simp_rw [single_square Q idem]
  have expand (A B : Mat d) :
      A * (B * (A * (B + 2))) = A * (B * (A * B)) + A * B * (A * 2) := by noncomm_ring
  simp_rw [expand, Matrix.trace_add, uniformMean_add]
  rw [averaged_cross_two P complete Q]
  have disappears (j : Fin k → Fin 3) :
      uniformMean (fun b => (selection P j * single Q b * (selection P j * 2)).trace) = 0 := by
    rw [uniformMean_trace, uniformMean_right, uniformMean_left]
    simp only [single_mean Q completeQ, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  simp [disappears, uniformMean_const]

end TernarySelected
