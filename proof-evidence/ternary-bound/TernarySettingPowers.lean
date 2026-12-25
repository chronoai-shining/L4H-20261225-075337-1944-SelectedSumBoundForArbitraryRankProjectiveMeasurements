import TernaryTraceBridge
import TernaryCompression
import CyclicWordTrace

open scoped BigOperators Matrix

namespace TernarySelected

abbrev Mat (d : Nat) := dfKUMMatrix d

def single {d : Nat} (P : Fin 3 → Mat d) (i : Fin 3) : Mat d := 3 • P i - 1

theorem sum_single {d : Nat} (P : Fin 3 → Mat d) (h : ∑ i, P i = 1) :
    ∑ i, single P i = 0 := by
  unfold single
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, h]
  simp

theorem single_square {d : Nat} (P : Fin 3 → Mat d) (h : ∀ i, P i * P i = P i)
    (i : Fin 3) : single P i ^ 2 = single P i + 2 := by
  unfold single
  calc
    _ = 9 • (P i * P i) - 6 • P i + 1 := by noncomm_ring
    _ = _ := by rw [h i]; simp only [show (2 : Mat d) = 1 + 1 by norm_num]; abel

theorem sum_single_powers {d : Nat} (P : Fin 3 → Mat d)
    (complete : ∑ i, P i = 1) (idem : ∀ i, P i * P i = P i) :
    (∑ i, single P i ^ 2) = 6 ∧ (∑ i, single P i ^ 3) = 6 ∧
      (∑ i, single P i ^ 4) = 18 ∧ (∑ i, single P i ^ 5) = 30 := by
  have mean := sum_single P complete
  have s2 (i : Fin 3) : single P i ^ 2 = single P i + 2 := single_square P idem i
  have threeConst (c : Mat d) : ∑ _i : Fin 3, c = 3 • c := by simp
  have s3 (i : Fin 3) : single P i ^ 3 = 3 • single P i + 2 := by
    rw [pow_succ, s2]
    calc
      _ = single P i ^ 2 + 2 • single P i := by noncomm_ring
      _ = _ := by rw [s2]; norm_num [nsmul_eq_mul]; noncomm_ring
  have s4 (i : Fin 3) : single P i ^ 4 = 5 • single P i + 6 := by
    rw [pow_succ, s3]
    calc
      _ = 3 • single P i ^ 2 + 2 • single P i := by noncomm_ring
      _ = _ := by rw [s2]; norm_num [nsmul_eq_mul]; noncomm_ring
  have s5 (i : Fin 3) : single P i ^ 5 = 11 • single P i + 10 := by
    rw [pow_succ, s4]
    calc
      _ = 5 • single P i ^ 2 + 6 • single P i := by noncomm_ring
      _ = _ := by rw [s2]; norm_num [nsmul_eq_mul]; noncomm_ring
  repeat' constructor
  · simp_rw [s2]
    rw [Finset.sum_add_distrib, mean, threeConst, zero_add]
    norm_num
  · simp_rw [s3]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, mean, threeConst, smul_zero, zero_add]
    norm_num
  · simp_rw [s4]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, mean, threeConst, smul_zero, zero_add]
    norm_num
  · simp_rw [s5]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, mean, threeConst, smul_zero, zero_add]
    norm_num

theorem centered_eq_sum_single {k d : Nat} (P : dfKUMTuple k 3 d) (j : Fin k → Fin 3) :
    centered P j = ∑ i, single (P i) (j i) := by
  unfold centered dfKUMSelectedSum single
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
  simp

end TernarySelected
