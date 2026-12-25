import MeasurementTarget
import BinarySigns

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

namespace MeasurementBinary

def flip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

private theorem both_outcomes {k d : Nat} (P : dfKUMTuple k 2 d) (h : dfKUMPVM P)
    (i : Fin k) (a : Fin 2) : P i a + P i (flip a) = 1 := by
  have complete := h.1.2 i
  rw [Fin.sum_univ_two] at complete
  fin_cases a
  · exact complete
  · simpa [flip, add_comm] using complete

private def observable {k d : Nat} (P : dfKUMTuple k 2 d) (i : Fin k) : dfKUMMatrix d :=
  P i 0 - P i 1

private theorem involution {k d : Nat} {P : dfKUMTuple k 2 d} (h : dfKUMPVM P) (i : Fin k) :
    observable P i ^ 2 = 1 := by
  have h₀ := h.2.1 i 0
  have h₁ := h.2.1 i 1
  have h₀₁ := h.2.2 i 0 1 (by decide)
  have h₁₀ := h.2.2 i 1 0 (by decide)
  calc
    _ = P i 0 * P i 0 - P i 0 * P i 1 - P i 1 * P i 0 + P i 1 * P i 1 := by
      unfold observable
      noncomm_ring
    _ = 1 := by
      rw [h₀, h₁, h₀₁, h₁₀, sub_zero, sub_zero]
      exact both_outcomes P h i 0

private theorem complement {k d : Nat} {P : dfKUMTuple k 2 d} (h : dfKUMPVM P)
    (j : Fin k → Fin 2) :
    dfKUMSelectedSum P j + dfKUMSelectedSum P (fun i => flip (j i)) = (k : dfKUMMatrix d) := by
  unfold dfKUMSelectedSum
  rw [← Finset.sum_add_distrib]
  simp_rw [both_outcomes P h]
  simp

private theorem signed_selection {k d : Nat} (P : dfKUMTuple k 2 d) (j : Fin k → Fin 2) :
    signs (observable P) j =
      dfKUMSelectedSum P j - dfKUMSelectedSum P (fun i => flip (j i)) := by
  unfold signs dfKUMSelectedSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have choices : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases choices (j i) with h | h <;> simp [h, observable, flip, neg_sub]

private theorem selected_nonnegative {k d : Nat} {P : dfKUMTuple k 2 d} (h : dfKUMPVM P)
    (j : Fin k → Fin 2) : 0 ≤ dfKUMSelectedSum P j := by
  exact Finset.sum_nonneg (fun i _ => (h.1.1 i (j i)).nonneg)

private theorem selected_le_max {k d : Nat} (P : dfKUMTuple k 2 d) (j : Fin k → Fin 2) :
    ‖dfKUMSelectedSum P j‖ ≤ dfKUMMaximumSelectedNorm P := by
  unfold dfKUMMaximumSelectedNorm
  rw [Finset.le_fold_max]
  exact Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩

theorem dichotomic_bound {k d : Nat} (hd : 0 < d) (P : dfKUMTuple k 2 d)
    (hP : dfKUMPVM P) :
    ((k : ℝ) + Real.sqrt k) / 2 ≤ dfKUMMaximumSelectedNorm P := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let M := dfKUMMaximumSelectedNorm P
  let r : ℝ := M + M - (k : ℝ)
  have Mnonnegative : 0 ≤ M :=
    (norm_nonneg (dfKUMSelectedSum P (fun _ => 0))).trans (selected_le_max P _)
  have max_order (j : Fin k → Fin 2) :
      dfKUMSelectedSum P j ≤ algebraMap ℝ (dfKUMMatrix d) M :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ Mnonnegative (selected_nonnegative hP j)).1
      (selected_le_max P j)
  have lower_upper (j : Fin k → Fin 2) :
      algebraMap ℝ (dfKUMMatrix d) (-r) ≤ signs (observable P) j ∧
      signs (observable P) j ≤ algebraMap ℝ (dfKUMMatrix d) r := by
    let S := dfKUMSelectedSum P j
    let T := dfKUMSelectedSum P (fun i => flip (j i))
    have comp : S + T = algebraMap ℝ (dfKUMMatrix d) (k : ℝ) := by
      simpa only [map_natCast] using complement hP j
    have upper (U : dfKUMMatrix d) (hU : U ≤ algebraMap ℝ (dfKUMMatrix d) M) :
        U + U - algebraMap ℝ (dfKUMMatrix d) (k : ℝ) ≤ algebraMap ℝ (dfKUMMatrix d) r := by
      have bound := sub_le_sub_right (add_le_add hU hU) (algebraMap ℝ (dfKUMMatrix d) (k : ℝ))
      simpa only [← map_add, ← map_sub] using bound
    rw [signed_selection]
    change algebraMap ℝ (dfKUMMatrix d) (-r) ≤ S - T ∧
      S - T ≤ algebraMap ℝ (dfKUMMatrix d) r
    constructor
    · rw [map_neg, neg_le, neg_sub]
      rw [show T - S = T + T - algebraMap ℝ (dfKUMMatrix d) (k : ℝ) by rw [← comp]; abel]
      exact upper T (max_order _)
    · rw [show S - T = S + S - algebraMap ℝ (dfKUMMatrix d) (k : ℝ) by rw [← comp]; abel]
      exact upper S (max_order _)
  have self_adjoint (j : Fin k → Fin 2) : IsSelfAdjoint (signs (observable P) j) := by
    rw [signed_selection]
    exact (IsSelfAdjoint.of_nonneg (selected_nonnegative hP j)).sub
      (IsSelfAdjoint.of_nonneg (selected_nonnegative hP _))
  have norm_bound (j : Fin k → Fin 2) : ‖signs (observable P) j‖ ≤ r := by
    have bounds := lower_upper j
    have sa := self_adjoint j
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (signs (observable P) j) sa with pos | neg
    · exact (le_algebraMap_iff_spectrum_le sa).1 bounds.2 _ pos
    · exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum sa).1 bounds.1 _ neg)
  have rn : 0 ≤ r := (norm_nonneg _).trans (norm_bound (fun _ => 0))
  have square_bound (j : Fin k → Fin 2) : ‖signs (observable P) j ^ 2‖ ≤ r ^ 2 := by
    calc
      _ = ‖star (signs (observable P) j) * signs (observable P) j‖ := by
        rw [pow_two, (self_adjoint j).star_eq]
      _ = ‖signs (observable P) j‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, pow_two]
      _ ≤ r ^ 2 := by
        nlinarith [norm_bound j, norm_nonneg (signs (observable P) j)]
  have sum_bound :
      ‖∑ j : Fin k → Fin 2, signs (observable P) j ^ 2‖ ≤
        (2 : ℝ) ^ k * r ^ 2 := by
    refine (norm_sum_le Finset.univ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin k → Fin 2, r ^ 2 := Finset.sum_le_sum (fun j _ => square_bound j)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have nat_norm (n : Nat) : ‖(n : dfKUMMatrix d)‖ = (n : ℝ) := by
    rw [← map_natCast (algebraMap ℝ (dfKUMMatrix d)), Algebra.algebraMap_eq_smul_one,
      norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [sum_squares k _ (involution hP), nat_norm] at sum_bound
  push_cast at sum_bound
  have kBound := le_of_mul_le_mul_left sum_bound (by positivity : (2 : ℝ) ^ k > 0)
  have rootBound := (Real.sqrt_le_left rn).2 kBound
  change ((k : ℝ) + Real.sqrt k) / 2 ≤ M
  dsimp [r] at rootBound
  linarith

end MeasurementBinary
