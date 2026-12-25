import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MeasurementBinary

def signs {R : Type*} [Ring R] {k : Nat} (a : Fin k → R) (s : Fin k → Fin 2) : R :=
  ∑ i, if s i = 0 then a i else -a i

theorem sum_squares {R : Type*} [Ring R] (k : Nat) (a : Fin k → R)
    (involution : ∀ i, a i ^ 2 = 1) :
    ∑ s : Fin k → Fin 2, signs a s ^ 2 = ((2 ^ k * k : Nat) : R) := by
  induction k with
  | zero => simp [signs]
  | succ k ih =>
    let tail : Fin k → R := fun i => a i.succ
    have split : ∑ s : Fin (k + 1) → Fin 2, signs a s ^ 2 =
        ∑ s : Fin k → Fin 2, ((a 0 + signs tail s) ^ 2 + (-a 0 + signs tail s) ^ 2) := by
      calc
        _ = ∑ uv : Fin 2 × (Fin k → Fin 2), signs a (Fin.cons uv.1 uv.2) ^ 2 := by
          exact ((Fin.consEquiv fun _ : Fin (k+1) => Fin 2).sum_comp
            (fun s => signs a s ^ 2)).symm
        _ = _ := by
          rw [Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl
          intro s _
          rw [Fin.sum_univ_two]
          simp [signs, Fin.sum_univ_succ, tail]
    rw [split]
    have cancel (s : Fin k → Fin 2) :
        (a 0 + signs tail s) ^ 2 + (-a 0 + signs tail s) ^ 2 =
          (1 + 1) + (signs tail s ^ 2 + signs tail s ^ 2) := by
      calc
        _ = (a 0 ^ 2 + a 0 ^ 2) + (signs tail s ^ 2 + signs tail s ^ 2) := by noncomm_ring
        _ = _ := by rw [involution]
    simp_rw [cancel]
    simp only [Finset.sum_add_distrib, ih tail (fun i => involution i.succ)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    congr 1
    rw [pow_succ]
    ring

end MeasurementBinary
