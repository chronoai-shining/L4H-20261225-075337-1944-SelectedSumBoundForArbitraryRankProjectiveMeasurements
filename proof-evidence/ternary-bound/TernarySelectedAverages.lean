import TernaryCrossAverages

open scoped BigOperators

namespace TernarySelected

theorem single_mean {d : Nat} (P : Fin 3 → Mat d) (complete : ∑ a, P a = 1) :
    uniformMean (single P) = 0 := by
  rw [uniformMean_ternary, sum_single P complete, smul_zero]

theorem selection_mean {k d : Nat} (P : dfKUMTuple k 3 d) (complete : ∀ i, ∑ a, P i a = 1) :
    uniformMean (selection P) = 0 := by
  rw [uniformMean_eq_selection, average_selection P complete]

theorem selection_square_mean {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (idem : ∀ i a, P i a * P i a = P i a) :
    uniformMean (fun j => selection P j ^ 2) = ((2 * k : Nat) : Mat d) := by
  rw [uniformMean_eq_selection, average_selection_square P complete idem]

private theorem inv_three_smul_cast {d : Nat} (n : Nat) :
    (3 : ℂ)⁻¹ • ((3 * n : Nat) : Mat d) = (n : Mat d) := by
  rw [← map_natCast (algebraMap ℂ (Mat d)), ← map_natCast (algebraMap ℂ (Mat d)) n]
  simp only [Algebra.algebraMap_eq_smul_one, smul_smul, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_mul]

theorem single_power_means {d : Nat} (P : Fin 3 → Mat d) (complete : ∑ a, P a = 1)
    (idem : ∀ a, P a * P a = P a) :
    uniformMean (fun a => single P a ^ 2) = 2 ∧
    uniformMean (fun a => single P a ^ 3) = 2 ∧
    uniformMean (fun a => single P a ^ 4) = 6 ∧
    uniformMean (fun a => single P a ^ 5) = 10 := by
  obtain ⟨t2, t3, t4, t5⟩ := sum_single_powers P complete idem
  simp_rw [uniformMean_ternary]
  rw [t2, t3, t4, t5]
  exact ⟨inv_three_smul_cast 2, inv_three_smul_cast 2,
    inv_three_smul_cast 6, inv_three_smul_cast 10⟩

theorem selection_cross_two_mean {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (A : Mat d) :
    uniformMean (fun j => selection P j * A * selection P j * A) =
      ∑ i, uniformMean (fun a => single (P i) a * A * single (P i) a * A) := by
  induction k with
  | zero => simp [selection, uniformMean_const]
  | succ k ih =>
    rw [uniformMean_split]
    simp_rw [selected_cons]
    rw [averaged_cross_two_add _ _ A (selection_mean _ (fun i => complete i.succ))
      (single_mean _ (complete 0)), ih _ (fun i => complete i.succ), Fin.sum_univ_succ, add_comm]

theorem selection_cross_three_mean {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (A : Mat d) :
    uniformMean (fun j => selection P j ^ 2 * A * selection P j * A) =
      ∑ i, uniformMean (fun a => single (P i) a ^ 2 * A * single (P i) a * A) := by
  induction k with
  | zero => simp [selection, uniformMean_const]
  | succ k ih =>
    rw [uniformMean_split]
    simp_rw [selected_cons]
    rw [averaged_cross_three_add _ _ A (selection_mean _ (fun i => complete i.succ))
      (single_mean _ (complete 0)), ih _ (fun i => complete i.succ), Fin.sum_univ_succ, add_comm]

end TernarySelected
