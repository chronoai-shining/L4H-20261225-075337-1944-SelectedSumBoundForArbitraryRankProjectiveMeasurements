import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

open scoped BigOperators ComplexOrder Matrix

namespace TernarySelected

theorem hermitian_compression_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (C : Fin 3 → Matrix ι ι ℂ)
    (hP : P.IsHermitian) (idempotent : P * P = P)
    (hC : ∀ b, (C b).IsHermitian)
    (complete : ∑ b, C b = P) :
    P.trace.re / 3 ≤ ∑ b, (C b * C b).trace.re := by
  let e : ℂ := (1 : ℂ) / 3
  let R : Matrix ι ι ℂ := e • P
  have Rhermitian : R.IsHermitian := by
    change (e • P)ᴴ = e • P
    rw [Matrix.conjTranspose_smul, hP.eq]
    congr 1
    simp [e]
  have square_nonneg (b : Fin 3) : 0 ≤ ((C b - R) * (C b - R)).trace.re := by
    have h : (C b - R).IsHermitian := by
      change (C b - R)ᴴ = C b - R
      rw [Matrix.conjTranspose_sub, (hC b).eq, Rhermitian.eq]
    have hp : ((C b - R) * (C b - R)).PosSemidef := by
      simpa only [h.eq] using Matrix.posSemidef_conjTranspose_mul_self (C b - R)
    exact (RCLike.nonneg_iff.mp hp.trace_nonneg).1
  have expand (b : Fin 3) :
      ((C b - R) * (C b - R)).trace.re =
      (C b * C b).trace.re - (C b * R).trace.re - (R * C b).trace.re +
        (R * R).trace.re := by
    rw [show (C b - R) * (C b - R) = C b * C b - C b * R - R * C b + R * R by
      noncomm_ring]
    simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
  have left : ∑ b, (C b * R).trace.re = (P * R).trace.re := by
    rw [← complete, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have right : ∑ b, (R * C b).trace.re = (R * P).trace.re := by
    rw [← complete, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have a : (P * R).trace.re = P.trace.re / 3 := by
    dsimp [R, e]
    rw [Matrix.mul_smul, idempotent, Matrix.trace_smul]
    norm_num [Complex.mul_re]
    ring
  have b : (R * P).trace.re = P.trace.re / 3 := by
    rw [Matrix.trace_mul_comm, a]
  have c : (R * R).trace.re = P.trace.re / 9 := by
    dsimp [R, e]
    rw [Matrix.mul_smul, Matrix.smul_mul, idempotent, smul_smul, Matrix.trace_smul]
    norm_num [Complex.mul_re]
    ring
  have bound := Finset.sum_nonneg (fun b (_ : b ∈ (Finset.univ : Finset (Fin 3))) => square_nonneg b)
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, left, right, a, b, c,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at bound
  linarith


theorem compression_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (Q : Fin 3 → Matrix ι ι ℂ)
    (hP : P.IsHermitian) (idempotent : P * P = P)
    (hQ : ∀ b, (Q b).IsHermitian)
    (complete : ∑ b, Q b = 1) :
    P.trace.re / 3 ≤ ∑ b, (P * Q b * P * Q b).trace.re := by
  let C := fun b => P * Q b * P
  have hC : ∀ b, (C b).IsHermitian := by
    intro b
    change (P * Q b * P)ᴴ = P * Q b * P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, (hQ b).eq, Matrix.mul_assoc]
  have sumC : ∑ b, C b = P := by
    unfold C
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, complete, Matrix.mul_one, idempotent]
  have bound := hermitian_compression_bound P C hP idempotent hC sumC
  have cyc (b : Fin 3) : (C b * C b).trace.re = (P * Q b * P * Q b).trace.re := by
    dsimp [C]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (P * Q b) P P, idempotent]
    rw [Matrix.trace_mul_comm _ P, ← Matrix.mul_assoc P (P * Q b * P) (Q b)]
    rw [← Matrix.mul_assoc P (P * Q b) P, ← Matrix.mul_assoc P P (Q b), idempotent]
  simpa only [cyc] using bound

theorem crossing_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Fin 3 → Matrix ι ι ℂ)
    (hP : ∀ a, (P a).IsHermitian) (idempotent : ∀ a, P a * P a = P a)
    (hQ : ∀ b, (Q b).IsHermitian)
    (completeP : ∑ a, P a = 1) (completeQ : ∑ b, Q b = 1) :
    (Fintype.card ι : ℝ) / 3 ≤ ∑ a, ∑ b, (P a * Q b * P a * Q b).trace.re := by
  have h := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    compression_bound (P a) Q (hP a) (idempotent a) hQ completeQ)
  rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, completeP] at h
  simpa using h


private theorem centered_crossing_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℂ) (idemP : P * P = P) (idemQ : Q * Q = Q) :
    ((3 • P - 1) * (3 • Q - 1) * (3 • P - 1) * (3 • Q - 1)).trace.re =
      81 * (P * Q * P * Q).trace.re - 72 * (P * Q).trace.re +
      3 * (P.trace.re + Q.trace.re) + (Fintype.card ι : ℝ) := by
  have tracePQP : (P * Q * P).trace = (P * Q).trace := by
    rw [Matrix.trace_mul_comm (P * Q) P, ← Matrix.mul_assoc, idemP]
  have traceQPQ : (Q * P * Q).trace = (P * Q).trace := by
    rw [Matrix.trace_mul_comm (Q * P) Q, ← Matrix.mul_assoc, idemQ, Matrix.trace_mul_comm]
  have expand :
      (3 • P - 1) * (3 • Q - 1) * (3 • P - 1) * (3 • Q - 1) =
        81 • (P * Q * P * Q) -
          27 • (Q * P * Q + P * P * Q + P * Q * Q + P * Q * P) +
          9 • (P * P + Q * Q + P * Q + P * Q + Q * P + P * Q) -
          6 • (P + Q) + 1 := by
    noncomm_ring
  rw [expand]
  simp only [idemP, Matrix.mul_assoc P Q Q, idemQ, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, traceQPQ, tracePQP, Matrix.trace_mul_comm Q P, Matrix.trace_one]
  norm_num [nsmul_eq_mul, Complex.mul_re]
  ring

theorem centered_crossing_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Fin 3 → Matrix ι ι ℂ)
    (hP : ∀ a, (P a).IsHermitian) (idemP : ∀ a, P a * P a = P a)
    (hQ : ∀ b, (Q b).IsHermitian) (idemQ : ∀ b, Q b * Q b = Q b)
    (completeP : ∑ a, P a = 1) (completeQ : ∑ b, Q b = 1) :
    -18 * (Fintype.card ι : ℝ) ≤
      ∑ a, ∑ b, ((3 • P a - 1) * (3 • Q b - 1) * (3 • P a - 1) * (3 • Q b - 1)).trace.re := by
  have lower := crossing_lower_bound P Q hP idemP hQ completeP completeQ
  have product (a : Fin 3) : ∑ b, (P a * Q b).trace.re = (P a).trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, completeQ, Matrix.mul_one]
  have singleP : ∑ a, (P a).trace.re = (Fintype.card ι : ℝ) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, completeP, Matrix.trace_one, Complex.natCast_re]
  have singleQ : ∑ b, (Q b).trace.re = (Fintype.card ι : ℝ) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, completeQ, Matrix.trace_one, Complex.natCast_re]
  have mixed : ∑ a, ∑ b, (P a * Q b).trace.re = (Fintype.card ι : ℝ) := by
    simpa only [product] using singleP
  have singles : ∑ a, ∑ b : Fin 3, ((P a).trace.re + (Q b).trace.re) =
      6 * (Fintype.card ι : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, singleP, singleQ]
    ring
  have collected :
      ∑ a, ∑ b, ((3 • P a - 1) * (3 • Q b - 1) * (3 • P a - 1) * (3 • Q b - 1)).trace.re =
        81 * (∑ a, ∑ b, (P a * Q b * P a * Q b).trace.re) -
        72 * (∑ a, ∑ b, (P a * Q b).trace.re) +
        3 * (∑ a, ∑ b : Fin 3, ((P a).trace.re + (Q b).trace.re)) +
        9 * (Fintype.card ι : ℝ) := by
    simp_rw [fun a b => centered_crossing_trace (P a) (Q b) (idemP a) (idemQ b)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [collected, mixed, singles]
  linarith

end TernarySelected
