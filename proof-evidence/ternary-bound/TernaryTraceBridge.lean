import TernaryBridge

open scoped BigOperators Matrix

namespace TernarySelected

theorem trace_pow_eq_sum_eigenvalues_pow {d : Nat} {B : dfKUMMatrix d}
    (hB : B.IsHermitian) (t : Nat) :
    (B ^ t).trace.re = ∑ i, hB.eigenvalues i ^ t := by
  let e := Unitary.conjStarAlgAut ℂ _ hB.eigenvectorUnitary
  have diagonalization : B = e (Matrix.diagonal (Complex.ofReal ∘ hB.eigenvalues)) :=
    hB.spectral_theorem
  calc
    _ = (e ((Matrix.diagonal (Complex.ofReal ∘ hB.eigenvalues)) ^ t)).trace.re := by
      rw [map_pow, ← diagonalization]
    _ = ((Matrix.diagonal (Complex.ofReal ∘ hB.eigenvalues)) ^ t).trace.re := by
      dsimp only [e]
      rw [Unitary.conjStarAlgAut_apply]
      rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    _ = _ := by
      simp only [Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum, Pi.pow_apply, Function.comp_apply,
        ← Complex.ofReal_pow, Complex.ofReal_re]

theorem averagePower_eq_trace_average {k d : Nat} {P : dfKUMTuple k 3 d}
    (hP : dfKUMPVM P) (t : Nat) :
    averagePower hP t = ((3 : ℝ) ^ k * d)⁻¹ *
      ∑ j : Fin k → Fin 3, ((centered P j) ^ t).trace.re := by
  simp only [averagePower, Fintype.sum_prod_type, eigenvalue, ← Finset.mul_sum,
    trace_pow_eq_sum_eigenvalues_pow (centered_isHermitian hP _) t]

end TernarySelected
