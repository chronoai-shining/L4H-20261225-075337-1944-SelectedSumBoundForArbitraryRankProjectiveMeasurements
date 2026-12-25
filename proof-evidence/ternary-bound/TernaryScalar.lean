import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TernarySelected

theorem largest_root (k : ℝ) (hk : 0 < k) (L : ℝ)
    (large : Real.sqrt (3 * k) ≤ L) (root : L ^ 3 - 3 * k * L - 2 * k = 0) :
    IsGreatest {x : ℝ | x ^ 3 - 3 * k * x - 2 * k = 0} L := by
  refine ⟨root, ?_⟩
  intro x hx
  by_contra! above
  have Lnonnegative := (Real.sqrt_nonneg (3 * k)).trans large
  have square := Real.sq_sqrt (show 0 ≤ 3 * k by positivity)
  have Lsquared : 3 * k ≤ L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr large)
      (show 0 ≤ L + Real.sqrt (3 * k) by positivity)]
  have factorPositive : 0 < x ^ 2 + x * L + L ^ 2 - 3 * k := by
    have xpos := Lnonnegative.trans_lt above
    nlinarith [mul_nonneg xpos.le Lnonnegative, sq_pos_of_pos xpos]
  have difference : (x - L) * (x ^ 2 + x * L + L ^ 2 - 3 * k) = 0 := by
    change x ^ 3 - 3 * k * x - 2 * k = 0 at hx
    linear_combination hx - root
  exact (mul_pos (sub_pos.mpr above) factorPositive).ne' difference

theorem exists_large_root (k : ℝ) (hk : 0 < k) :
    ∃ L : ℝ, Real.sqrt (3 * k) ≤ L ∧ L ^ 3 - 3 * k * L - 2 * k = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - 3 * k * x - 2 * k
  let a := Real.sqrt (3 * k)
  let b := a + 2
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have aSq : a ^ 2 = 3 * k := Real.sq_sqrt (by positivity)
  have ab : a ≤ b := by dsimp [b]; linarith
  have fa : f a ≤ 0 := by
    have e : f a = -2 * k := by dsimp [f]; linear_combination a * aSq
    linarith
  have fb : 0 ≤ f b := by
    have e : f b = 10 * k + 12 * a + 8 := by
      dsimp [f, b]
      linear_combination (a + 6) * aSq
    linarith
  have continuous : Continuous f := by unfold f; fun_prop
  obtain ⟨L, hmem, heq⟩ := intermediate_value_Icc ab continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨fa, fb⟩)
  exact ⟨L, hmem.1, heq⟩

theorem support_reaches_root {ι : Type*} [Fintype ι]
    (weight value : ι → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (k correction L : ℝ) (hk : 0 < k) (hc : 0 ≤ correction)
    (large : Real.sqrt (3 * k) ≤ L) (root : L ^ 3 - 3 * k * L - 2 * k = 0)
    (m0 : ∑ i, weight i = 1)
    (m1 : ∑ i, weight i * value i = 0)
    (m2 : ∑ i, weight i * value i ^ 2 = 2 * k)
    (m3 : ∑ i, weight i * value i ^ 3 = 2 * k)
    (m4 : ∑ i, weight i * value i ^ 4 = 6 * k ^ 2 + 2 * correction)
    (m5 : ∑ i, weight i * value i ^ 5 = 10 * k ^ 2 + 10 * correction) :
    ∃ i, 0 < weight i ∧ L ≤ value i := by
  let q : ℝ → ℝ := fun x => x ^ 2 + L * x + (L ^ 2 - 3 * k)
  have Lnonnegative := (Real.sqrt_nonneg (3 * k)).trans large
  have Lsquared : 3 * k ≤ L ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 3 * k by positivity),
      mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ L + Real.sqrt (3 * k) by positivity)]
  have mean_q : ∑ i, weight i * q (value i) = L ^ 2 - k := by
    have form (i : ι) : weight i * q (value i) = weight i * value i ^ 2 +
        L * (weight i * value i) + (L ^ 2 - 3 * k) * weight i := by unfold q; ring
    simp_rw [form]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      m0, m1, m2]
    ring
  have mean_product : ∑ i, weight i * (value i - L) * q (value i) ^ 2 =
      (10 + 2 * L) * correction := by
    have factor (x : ℝ) : (x - L) * q x = x ^ 3 - 3 * k * x - 2 * k := by
      dsimp [q]; linear_combination -root
    have form (i : ι) : weight i * (value i - L) * q (value i) ^ 2 =
        weight i * value i ^ 5 + L * (weight i * value i ^ 4) +
        (L ^ 2 - 6 * k) * (weight i * value i ^ 3) +
        (-3 * k * L - 2 * k) * (weight i * value i ^ 2) +
        (-3 * k * (L ^ 2 - 3 * k) - 2 * k * L) * (weight i * value i) +
        (-2 * k * (L ^ 2 - 3 * k)) * weight i := by
      calc
        _ = weight i * ((value i - L) * q (value i)) * q (value i) := by ring
        _ = _ := by rw [factor]; unfold q; ring
    simp only [form, Finset.sum_add_distrib, ← Finset.mul_sum, m0, m1, m2, m3, m4, m5]
    ring
  by_contra! absent
  have term_le (i : ι) : weight i * (value i - L) * q (value i) ^ 2 ≤ 0 := by
    by_cases positive : 0 < weight i
    · have low := absent i positive
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos positive.le (sub_nonpos.mpr low.le)) (sq_nonneg _)
    · simp [le_antisymm (le_of_not_gt positive) (nonnegative i)]
  have one_strict : ∃ i, weight i * (value i - L) * q (value i) ^ 2 < 0 := by
    by_contra! noStrict
    have all_zero (i : ι) : weight i * q (value i) = 0 := by
      by_cases positive : 0 < weight i
      · have low := absent i positive
        have difference : weight i * (value i - L) < 0 :=
          mul_neg_of_pos_of_neg positive (sub_neg.mpr low)
        have zero : q (value i) = 0 := by
          by_contra nz
          exact (not_lt_of_ge (noStrict i)) (mul_neg_of_neg_of_pos difference (sq_pos_of_ne_zero nz))
        rw [zero, mul_zero]
      · simp [le_antisymm (le_of_not_gt positive) (nonnegative i)]
    simp only [all_zero, Finset.sum_const_zero] at mean_q
    linarith
  obtain ⟨i, strict⟩ := one_strict
  have sumNegative : ∑ i, weight i * (value i - L) * q (value i) ^ 2 < 0 := by
    simpa using Finset.sum_lt_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => term_le i)
      ⟨i, Finset.mem_univ _, strict⟩
  rw [mean_product] at sumNegative
  exact (not_lt_of_ge (mul_nonneg (by positivity) hc)) sumNegative

end TernarySelected
