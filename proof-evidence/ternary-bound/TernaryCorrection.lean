import TernaryLowMoments
import TernaryCrossTrace

open scoped BigOperators

namespace TernarySelected

noncomputable def correction {k d : Nat} (P : dfKUMTuple k 3 d) : ℂ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
    (cross (P j) (P i) + 2 * (d : ℂ))

theorem correction_succ {k d : Nat} (P : dfKUMTuple (k + 1) 3 d) :
    correction P = correction (fun i => P i.succ) + newCorrection (fun i => P i.succ) (P 0) := by
  unfold correction newCorrection
  rw [Fin.sum_univ_succ]
  have indexZero :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => 0 < j),
        (cross (P j) (P 0) + 2 * (d : ℂ)) =
      ∑ j : Fin k, (cross (P j.succ) (P 0) + 2 * (d : ℂ)) := by
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp
  rw [indexZero, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp

theorem correction_real_nonnegative {k d : Nat} (P : dfKUMTuple k 3 d) (hP : dfKUMPVM P) :
    0 ≤ (correction P).re := by
  unfold correction
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  have source := centered_crossing_lower_bound (P j) (P i)
    (fun a => (hP.1.1 j a).1) (hP.2.1 j)
    (fun a => (hP.1.1 i a).1) (hP.2.1 i) (hP.1.2 j) (hP.1.2 i)
  have expand :
      (cross (P j) (P i)).re =
        (∑ a, ∑ b, (single (P j) a * single (P i) b * single (P j) a * single (P i) b).trace.re) / 9 := by
    simp only [cross, uniformMean_ternary, smul_eq_mul, Complex.mul_re, Complex.re_sum]
    norm_num [← Finset.mul_sum]
    ring
  have realTwo : (2 : ℂ).re = 2 := by norm_num
  rw [Complex.add_re, expand, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    realTwo, mul_zero, sub_zero]
  simp only [Fintype.card_fin] at source
  unfold single
  linarith

end TernarySelected
