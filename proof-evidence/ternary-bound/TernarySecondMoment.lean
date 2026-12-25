import TernarySingletonWords

open scoped BigOperators

namespace TernarySelected

noncomputable def averageMatrix {k d : Nat}
    (f : (Fin k → Fin 3) → Mat d) : Mat d :=
  ((3 : ℂ) ^ k)⁻¹ • ∑ j, f j

theorem averageMatrix_succ {k d : Nat} (f : (Fin (k + 1) → Fin 3) → Mat d) :
    averageMatrix f = averageMatrix (fun tail : Fin k → Fin 3 =>
      (3 : ℂ)⁻¹ • ∑ a : Fin 3, f (Fin.cons a tail)) := by
  have split : ∑ j, f j = ∑ tail : Fin k → Fin 3, ∑ a : Fin 3, f (Fin.cons a tail) := by
    calc
      _ = ∑ uv : Fin 3 × (Fin k → Fin 3), f (Fin.cons uv.1 uv.2) :=
        ((Fin.consEquiv fun _ : Fin (k + 1) => Fin 3).sum_comp f).symm
      _ = _ := Fintype.sum_prod_type_right _
  unfold averageMatrix
  rw [split, ← Finset.smul_sum, smul_smul, pow_succ, mul_inv_rev]
  rw [mul_comm]

theorem averageMatrix_const {k d : Nat} (C : Mat d) :
    averageMatrix (fun _ : Fin k → Fin 3 => C) = C := by
  unfold averageMatrix
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (3 : ℂ) ≠ 0)), one_smul]

noncomputable def selection {k d : Nat} (P : dfKUMTuple k 3 d) (j : Fin k → Fin 3) : Mat d :=
  ∑ i, single (P i) (j i)

theorem selected_cons {k d : Nat} (P : dfKUMTuple (k + 1) 3 d)
    (a : Fin 3) (j : Fin k → Fin 3) :
    selection P (Fin.cons a j) = selection (fun i => P i.succ) j + single (P 0) a := by
  unfold selection
  rw [Fin.sum_univ_succ, Fin.cons_zero, add_comm]
  simp only [Fin.cons_succ]

private theorem sum_pow_two {d : Nat} (A : Mat d) (P : Fin 3 → Mat d)
    (mean : ∑ i, P i = 1) (idem : ∀ i, P i * P i = P i) :
    ∑ a, (A + single P a) ^ 2 = 3 • (A ^ 2 + 2) := by
  have h1 := sum_single P mean
  have h2 := (sum_single_powers P mean idem).1
  have expansion (B : Mat d) : (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by noncomm_ring
  simp_rw [expansion]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Matrix.mul_sum, ← Matrix.sum_mul, h1, h2]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_add]
  norm_num [nsmul_eq_mul]

private theorem sum_pow_one {d : Nat} (A : Mat d) (P : Fin 3 → Mat d)
    (mean : ∑ i, P i = 1) :
    ∑ a : Fin 3, (A + single P a) = 3 • A := by
  rw [Finset.sum_add_distrib, sum_single P mean, add_zero]
  simp

theorem average_selection {k d : Nat} (P : dfKUMTuple k 3 d)
    (mean : ∀ i, ∑ a, P i a = 1) : averageMatrix (selection P) = 0 := by
  induction k with
  | zero =>
    simp [selection, averageMatrix]
  | succ k ih =>
    rw [averageMatrix_succ]
    simp_rw [selected_cons, sum_pow_one _ _ (mean 0), ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_smul]
    exact ih (fun i => P i.succ) (fun i => mean i.succ)

theorem average_selection_square {k d : Nat} (P : dfKUMTuple k 3 d)
    (mean : ∀ i, ∑ a, P i a = 1) (idem : ∀ i a, P i a * P i a = P i a) :
    averageMatrix (fun j => selection P j ^ 2) = ((2 * k : Nat) : Mat d) := by
  induction k with
  | zero => simp [selection, averageMatrix]
  | succ k ih =>
    rw [averageMatrix_succ]
    simp_rw [selected_cons, sum_pow_two _ _ (mean 0) (idem 0), ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_smul]
    rw [show averageMatrix (fun j => selection (fun i => P i.succ) j ^ 2 + 2) =
      averageMatrix (fun j => selection (fun i => P i.succ) j ^ 2) +
      averageMatrix (fun _ : Fin k → Fin 3 => (2 : Mat d)) by
        simp only [averageMatrix, Finset.sum_add_distrib, smul_add]]
    rw [averageMatrix_const, ih (fun i => P i.succ) (fun i => mean i.succ) (fun i => idem i.succ)]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.cast_add, Nat.cast_ofNat]

end TernarySelected
