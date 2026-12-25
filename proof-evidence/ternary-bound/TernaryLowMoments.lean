import TernarySelectedAverages
import CyclicWordTrace

open scoped BigOperators

namespace TernarySelected

theorem uniformMean_nsmul {ι A : Type*} [Fintype ι] [AddCommMonoid A] [Module ℂ A]
    (n : Nat) (f : ι → A) :
    uniformMean (fun i => n • f i) = n • uniformMean f := by
  simp only [← Nat.cast_smul_eq_nsmul ℂ, uniformMean_smul]

theorem uniformMean_product_trace {ι κ : Type*} [Fintype ι] [Fintype κ] {d : Nat}
    (X : ι → Mat d) (Y : κ → Mat d) :
    uniformMean (fun i => uniformMean (fun j => (X i * Y j).trace)) =
      (uniformMean X * uniformMean Y).trace := by
  simp only [uniformMean_trace, uniformMean_left, uniformMean_right]

noncomputable def traceMoment {k d : Nat} (P : dfKUMTuple k 3 d) (n : ℕ) : ℂ :=
  uniformMean (fun j => (selection P j ^ n).trace)

theorem trace_natCast (d n : ℕ) : ((n : Mat d)).trace = (n : ℂ) * (d : ℂ) := by
  rw [← map_natCast (algebraMap ℂ (Mat d)), Algebra.algebraMap_eq_smul_one,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

theorem traceMoment_one {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) : traceMoment P 1 = 0 := by
  simp only [traceMoment, pow_one, uniformMean_trace, selection_mean P complete, Matrix.trace_zero]

theorem traceMoment_two {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (idem : ∀ i a, P i a * P i a = P i a) :
    traceMoment P 2 = 2 * (k : ℂ) * (d : ℂ) := by
  rw [traceMoment, uniformMean_trace, selection_square_mean P complete idem, trace_natCast]
  norm_cast

theorem traceMoment_three {k d : Nat} (P : dfKUMTuple k 3 d)
    (complete : ∀ i, ∑ a, P i a = 1) (idem : ∀ i a, P i a * P i a = P i a) :
    traceMoment P 3 = 2 * (k : ℂ) * (d : ℂ) := by
  induction k with
  | zero => simp [traceMoment, selection, uniformMean_const]
  | succ k ih =>
    rw [traceMoment, uniformMean_split]
    simp_rw [selected_cons, trace_add_pow_three, uniformMean_add, uniformMean_nsmul]
    simp only [uniformMean_const]
    rw [uniformMean_product_trace, uniformMean_product_trace,
      single_mean (P 0) (complete 0),
      selection_mean (fun i => P i.succ) (fun i => complete i.succ),
      Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, smul_zero, add_zero,
      add_zero]
    simp_rw [uniformMean_trace, (single_power_means (P 0) (complete 0) (idem 0)).2.1]
    rw [← uniformMean_trace]
    change traceMoment (fun i => P i.succ) 3 + (2 : Mat d).trace = _
    have trace_two : (2 : Mat d).trace = 2 * (d : ℂ) := by simpa only [Nat.cast_ofNat] using trace_natCast d 2
    rw [ih _ (fun i => complete i.succ) (fun i => idem i.succ), trace_two]
    push_cast
    ring

end TernarySelected
