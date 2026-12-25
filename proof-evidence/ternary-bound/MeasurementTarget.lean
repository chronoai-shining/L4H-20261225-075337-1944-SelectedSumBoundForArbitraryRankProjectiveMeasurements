import Mathlib

open scoped BigOperators ComplexOrder

abbrev dfKUMMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev dfKUMTuple (k n d : ℕ) := Fin k → Fin n → dfKUMMatrix d

def dfKUMPOVM {k n d : ℕ} (A : dfKUMTuple k n d) : Prop :=
  (∀ x a, (A x a).PosSemidef) ∧
    ∀ x, (∑ a : Fin n, A x a) = 1

def dfKUMPVM {k n d : ℕ} (P : dfKUMTuple k n d) : Prop :=
  dfKUMPOVM P ∧
    (∀ x a, P x a * P x a = P x a) ∧
    (∀ x a b, a ≠ b → P x a * P x b = 0)

noncomputable def dfKUMCycleSum {k n d : ℕ} (A : dfKUMTuple k n d)
    (j : Fin k → Fin n) (x : Fin k) : dfKUMMatrix d := by
  classical
  exact
    ∑ order ∈ (Finset.univ : Finset (Fin (k - 1) ↪ Fin k)).filter
      (fun order => ∀ i, order i ≠ x),
      A x (j x) *
        (List.ofFn (fun i : Fin (k - 1) => A (order i) (j (order i)))).prod *
        A x (j x)

noncomputable def dfKUMAlgebraic {k n d : ℕ} (A : dfKUMTuple k n d) : Prop :=
  dfKUMPOVM A ∧
    ∀ (j : Fin k → Fin n) (x : Fin k),
      dfKUMCycleSum A j x =
        (((k - 1).factorial : ℂ) / (n : ℂ) ^ (k - 1)) • A x (j x)

noncomputable def dfKUMMu (k n : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (min k n + 1),
    Polynomial.C
        ((-1 : ℂ) ^ i * (i.factorial : ℂ) * (k.choose i : ℂ) *
          (n.choose i : ℂ) / (n : ℂ) ^ i) *
      Polynomial.X ^ (n - i)

noncomputable def dfKUMSpectral {k n d : ℕ} (r : ℕ)
    (P : dfKUMTuple k n d) : Prop :=
  0 < r ∧ d = n * r ∧ dfKUMPVM P ∧
    (∀ x a, (P x a).rank = r) ∧
    ∀ j : Fin k → Fin n, (∑ x : Fin k, P x (j x)).charpoly = dfKUMMu k n ^ r

noncomputable def dfKUMSelectedSum {k n d : ℕ} (P : dfKUMTuple k n d)
    (j : Fin k → Fin n) : dfKUMMatrix d :=
  ∑ x : Fin k, P x (j x)

open scoped Matrix.Norms.L2Operator

def dfKUMLargestRoot (k n : ℕ) (lam : ℝ) : Prop :=
  IsGreatest { s : ℝ | (dfKUMMu k n).eval (s : ℂ) = 0 } lam

noncomputable def dfKUMMaximumSelectedNorm {k n d : ℕ}
    (P : dfKUMTuple k n d) : ℝ :=
  Finset.univ.fold max 0 (fun j : Fin k → Fin n => ‖dfKUMSelectedSum P j‖)

def dfKUMSelectedSumLowerBound {k n d : ℕ}
    (P : dfKUMTuple k n d) (lam : ℝ) : Prop :=
  lam ≤ dfKUMMaximumSelectedNorm P

/-- The arbitrary-rank extension of the source inequality and its stated
spectral sufficiency direction. -/
def wishpool_target_prop : Prop :=
  ∀ k n : ℕ, 2 ≤ k → 2 ≤ n →
    ∃ lam : ℝ, dfKUMLargestRoot k n lam ∧
      ∀ d : ℕ, 0 < d → ∀ P : dfKUMTuple k n d, dfKUMPVM P →
        dfKUMSelectedSumLowerBound P lam ∧
          ((∃ r : ℕ, dfKUMSpectral r P) → dfKUMMaximumSelectedNorm P = lam)
