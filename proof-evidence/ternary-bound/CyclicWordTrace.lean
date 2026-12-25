import Mathlib.Data.List.Rotate
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

namespace TernarySelected

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private def wordKey (w : List Bool) : Nat :=
  w.foldl (fun n b => 2 * n + b.toNat) 0

private def canonical (w : List Bool) : List Bool :=
  w.rotate (((List.range w.length).argmin (fun i => wordKey (w.rotate i))).getD 0)

private def evaluateWord {R : Type*} [Monoid R] (A B : R) (w : List Bool) : R :=
  (w.map (fun b => if b then B else A)).prod

private theorem add_pow_as_words {R : Type*} [Semiring R] (A B : R) (n : Nat) :
    (A + B) ^ n = ((words n).map (evaluateWord A B)).sum := by
  induction n with
  | zero => simp [words, evaluateWord]
  | succ n ih =>
    rw [pow_succ', ih, add_mul, words, List.map_append, List.sum_append]
    simp only [List.map_map, Function.comp_def, evaluateWord, List.map_cons, Bool.false_eq_true,
      ite_false, ite_true, List.prod_cons, List.sum_map_mul_left]
    rfl

private theorem eval_trace_rotate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A B : Matrix ι ι R) (w : List Bool) (i : Nat) :
    (evaluateWord A B (w.rotate i)).trace = (evaluateWord A B w).trace := by
  unfold evaluateWord
  rw [List.rotate_eq_drop_append_take_mod, List.map_append, List.prod_append, Matrix.trace_mul_comm,
    ← List.prod_append, ← List.map_append, w.take_append_drop]

private theorem trace_power {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A B : Matrix ι ι R) (n : Nat) :
    ((A + B) ^ n).trace = (((words n).map canonical).map fun w => (evaluateWord A B w).trace).sum := by
  rw [add_pow_as_words]
  change (Matrix.traceLinearMap ι R R) (((words n).map (evaluateWord A B)).sum) = _
  rw [map_list_sum]
  simp only [List.map_map, Function.comp_def, Matrix.traceLinearMap_apply, canonical, eval_trace_rotate]

private def cyclicFour : List (List Bool) :=
  [([false,false,false,false], 1), ([false,false,false,true], 4),
    ([false,false,true,true], 4), ([false,true,false,true], 2),
    ([false,true,true,true], 4), ([true,true,true,true], 1)].flatMap
    fun (w, c) => List.replicate c w

private def cyclicFive : List (List Bool) :=
  [([false,false,false,false,false], 1), ([false,false,false,false,true], 5),
    ([false,false,false,true,true], 5), ([false,false,true,false,true], 5),
    ([false,false,true,true,true], 5), ([false,true,false,true,true], 5),
    ([false,true,true,true,true], 5), ([true,true,true,true,true], 1)].flatMap
    fun (w, c) => List.replicate c w

private theorem groupedFour : ((words 4).map canonical).Perm cyclicFour := by decide +kernel

private theorem groupedFive : ((words 5).map canonical).Perm cyclicFive := by decide +kernel

theorem trace_add_pow_four {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A B : Matrix ι ι R) :
    ((A + B) ^ 4).trace =
      (A ^ 4).trace + 4 • (A ^ 3 * B).trace + 4 • (A ^ 2 * B ^ 2).trace +
      2 • (A * (B * (A * B))).trace + 4 • (A * B ^ 3).trace + (B ^ 4).trace := by
  rw [trace_power, (groupedFour.map (fun w => (evaluateWord A B w).trace)).sum_eq]
  simp [cyclicFour, evaluateWord, pow_succ, Matrix.mul_assoc, add_assoc]
  rw [show (4 : R) = 1 + 1 + 1 + 1 by norm_num, show (2 : R) = 1 + 1 by norm_num]
  simp only [add_mul, one_mul, add_assoc]

theorem trace_add_pow_five {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A B : Matrix ι ι R) :
    ((A + B) ^ 5).trace =
      (A ^ 5).trace + 5 • (A ^ 4 * B).trace + 5 • (A ^ 3 * B ^ 2).trace +
      5 • (A ^ 2 * (B * (A * B))).trace + 5 • (A ^ 2 * B ^ 3).trace +
      5 • (A * (B * (A * B ^ 2))).trace + 5 • (A * B ^ 4).trace + (B ^ 5).trace := by
  rw [trace_power, (groupedFive.map (fun w => (evaluateWord A B w).trace)).sum_eq]
  simp [cyclicFive, evaluateWord, pow_succ, Matrix.mul_assoc, add_assoc]
  rw [show (5 : R) = 1 + 1 + 1 + 1 + 1 by norm_num]
  simp only [add_mul, one_mul, add_assoc]

private def cyclicThree : List (List Bool) :=
  [([false,false,false], 1), ([false,false,true], 3),
    ([false,true,true], 3), ([true,true,true], 1)].flatMap
    fun (w, c) => List.replicate c w

private theorem groupedThree : ((words 3).map canonical).Perm cyclicThree := by decide +kernel

theorem trace_add_pow_three {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A B : Matrix ι ι R) :
    ((A + B) ^ 3).trace =
      (A ^ 3).trace + 3 • (A ^ 2 * B).trace + 3 • (A * B ^ 2).trace + (B ^ 3).trace := by
  rw [trace_power, (groupedThree.map (fun w => (evaluateWord A B w).trace)).sum_eq]
  simp [cyclicThree, evaluateWord, pow_succ, Matrix.mul_assoc, add_assoc]
  rw [show (3 : R) = 1 + 1 + 1 by norm_num]
  simp only [add_mul, one_mul, add_assoc]

end TernarySelected
