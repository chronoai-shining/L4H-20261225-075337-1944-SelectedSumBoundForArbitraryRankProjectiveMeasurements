import TernaryRoot

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

namespace TernarySelected

noncomputable def centered {k d : Nat} (P : dfKUMTuple k 3 d) (j : Fin k → Fin 3) : dfKUMMatrix d :=
  3 • dfKUMSelectedSum P j - (k : dfKUMMatrix d)

theorem centered_isHermitian {k d : Nat} {P : dfKUMTuple k 3 d}
    (hP : dfKUMPVM P) (j : Fin k → Fin 3) : (centered P j).IsHermitian := by
  have hS : 0 ≤ dfKUMSelectedSum P j :=
    Finset.sum_nonneg (fun i _ => (hP.1.1 i (j i)).nonneg)
  have sa : IsSelfAdjoint (centered P j) := by
    unfold centered
    exact (IsSelfAdjoint.of_nonneg (nsmul_nonneg hS 3)).sub
      (show IsSelfAdjoint (k : dfKUMMatrix d) by simp [IsSelfAdjoint])
  exact sa.star_eq

noncomputable def eigenvalue {k d : Nat} {P : dfKUMTuple k 3 d} (hP : dfKUMPVM P)
    (u : (Fin k → Fin 3) × Fin d) : ℝ :=
  (centered_isHermitian hP u.1).eigenvalues u.2

noncomputable def averagePower {k d : Nat} {P : dfKUMTuple k 3 d}
    (hP : dfKUMPVM P) (t : Nat) : ℝ :=
  ∑ u : (Fin k → Fin 3) × Fin d,
    ((3 : ℝ) ^ k * d)⁻¹ * eigenvalue hP u ^ t

theorem ternary_lower_bound_from_moments {k d : Nat} (hk : 2 ≤ k) (hd : 0 < d)
    {P : dfKUMTuple k 3 d} (hP : dfKUMPVM P) (C : ℝ) (hC : 0 ≤ C)
    (m1 : averagePower hP 1 = 0) (m2 : averagePower hP 2 = 2 * (k : ℝ))
    (m3 : averagePower hP 3 = 2 * (k : ℝ))
    (m4 : averagePower hP 4 = 6 * (k : ℝ) ^ 2 + 2 * C)
    (m5 : averagePower hP 5 = 10 * (k : ℝ) ^ 2 + 10 * C) :
    ∃ lam, dfKUMLargestRoot k 3 lam ∧ dfKUMSelectedSumLowerBound P lam := by
  classical
  obtain ⟨L, hL, root, hroot⟩ := ternary_largest_root hk
  refine ⟨((k : ℝ) + L) / 3, hroot, ?_⟩
  let uWeight : ((Fin k → Fin 3) × Fin d) → ℝ := fun _ => ((3 : ℝ) ^ k * d)⁻¹
  have weight_pos : 0 < ((3 : ℝ)^k * d) := by positivity
  have m0 : ∑ u, uWeight u = 1 := by
    simp only [uWeight, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ weight_pos.ne'
  obtain ⟨u, _, hvalue⟩ := support_reaches_root uWeight (eigenvalue hP) (fun _ => inv_nonneg.mpr weight_pos.le)
    (k : ℝ) C L (by positivity) hC hL root m0 (by simpa [averagePower, uWeight] using m1)
    m2 m3 m4 m5
  let M := dfKUMMaximumSelectedNorm P
  have Cnorm : ‖dfKUMSelectedSum P u.1‖ ≤ M := by
    unfold M dfKUMMaximumSelectedNorm
    rw [Finset.le_fold_max]
    exact Or.inr ⟨u.1, Finset.mem_univ _, le_rfl⟩
  have Snonneg : 0 ≤ dfKUMSelectedSum P u.1 := Finset.sum_nonneg
    (fun i _ => (hP.1.1 i (u.1 i)).nonneg)
  have Mnonneg : 0 ≤ M := (norm_nonneg _).trans Cnorm
  have ordered : dfKUMSelectedSum P u.1 ≤ algebraMap ℝ (dfKUMMatrix d) M :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ Mnonneg Snonneg).mp Cnorm
  have centeredOrder : centered P u.1 ≤ algebraMap ℝ (dfKUMMatrix d) (3 * M - (k : ℝ)) := by
    have h := sub_le_sub_right (nsmul_le_nsmul_right ordered 3) (k : dfKUMMatrix d)
    rw [← map_nsmul, ← map_natCast (algebraMap ℝ (dfKUMMatrix d)), ← map_sub] at h
    simpa [centered, nsmul_eq_mul] using h
  have spectral : eigenvalue hP u ∈ spectrum ℝ (centered P u.1) :=
    (centered_isHermitian hP u.1).eigenvalues_mem_spectrum_real u.2
  have hSA : IsSelfAdjoint (centered P u.1) := (centered_isHermitian hP u.1).eq
  have bound := (le_algebraMap_iff_spectrum_le hSA).mp centeredOrder _ spectral
  change ((k : ℝ) + L) / 3 ≤ M
  linarith

end TernarySelected
