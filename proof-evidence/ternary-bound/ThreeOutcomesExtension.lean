import ThreeOutcomesLowerBound

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

namespace TernarySelected

theorem spectral_equality {k n d : Nat} [NeZero d] [Nonempty (Fin n)]
    {P : dfKUMTuple k n d} {lam : ℝ}
    (largest : dfKUMLargestRoot k n lam) {r : Nat}
    (spectral : dfKUMSpectral r P) : dfKUMMaximumSelectedNorm P = lam := by
  obtain ⟨rpos, _, positive, _, charpoly⟩ := spectral
  have norm_eq (j : Fin k → Fin n) : ‖dfKUMSelectedSum P j‖ = lam := by
    let S := dfKUMSelectedSum P j
    have Spos : 0 ≤ S := Finset.sum_nonneg (fun i _ => (positive.1.1 i (j i)).nonneg)
    have same_roots (x : ℝ) : x ∈ spectrum ℝ S ↔ (dfKUMMu k n).eval (x : ℂ) = 0 := by
      rw [← spectrum.algebraMap_mem_iff ℂ, Matrix.mem_spectrum_iff_isRoot_charpoly,
        Polynomial.IsRoot.def]
      change ((dfKUMSelectedSum P j).charpoly).eval (x : ℂ) = 0 ↔ _
      rw [dfKUMSelectedSum, charpoly j, Polynomial.eval_pow]
      exact ⟨eq_zero_of_pow_eq_zero, fun h => by rw [h, zero_pow rpos.ne']⟩
    apply le_antisymm
    · exact largest.2 ((same_roots ‖S‖).1 (CStarAlgebra.norm_mem_spectrum_of_nonneg S Spos))
    · exact (Real.le_norm_self lam).trans (spectrum.norm_le_norm_of_mem ((same_roots lam).2 largest.1))
  let j : Fin k → Fin n := fun _ => Classical.choice inferInstance
  unfold dfKUMMaximumSelectedNorm
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨(norm_nonneg (dfKUMSelectedSum P j)).trans_eq (norm_eq j), fun i _ => (norm_eq i).le⟩
  · rw [Finset.le_fold_max]
    exact Or.inr ⟨j, Finset.mem_univ _, (norm_eq j).ge⟩

theorem three_outcomes_extension (k : Nat) (hk : 2 ≤ k) :
    ∃ lam : ℝ, dfKUMLargestRoot k 3 lam ∧
      ∀ d : Nat, 0 < d → ∀ P : dfKUMTuple k 3 d, dfKUMPVM P →
        dfKUMSelectedSumLowerBound P lam ∧
          ((∃ r, dfKUMSpectral r P) → dfKUMMaximumSelectedNorm P = lam) := by
  obtain ⟨L, _, _, largest⟩ := ternary_largest_root hk
  refine ⟨((k : ℝ) + L) / 3, largest, ?_⟩
  intro d hd P hP
  have bound := three_outcomes_lower_bound hk hd hP
  obtain ⟨other, other_largest, lower⟩ := bound
  rw [other_largest.unique largest] at lower
  refine ⟨lower, ?_⟩
  rintro ⟨r, hs⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  exact spectral_equality largest hs

end TernarySelected
