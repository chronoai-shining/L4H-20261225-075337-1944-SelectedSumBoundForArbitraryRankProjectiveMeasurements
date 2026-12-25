import TernarySecondMoment

open scoped BigOperators

namespace TernarySelected

noncomputable def uniformMean {ι A : Type*} [Fintype ι] [AddCommMonoid A] [Module ℂ A]
    (f : ι → A) : A :=
  ((Fintype.card ι : ℂ)⁻¹) • ∑ i, f i

theorem uniformMean_const {ι A : Type*} [Fintype ι] [Nonempty ι]
    [AddCommMonoid A] [Module ℂ A] (X : A) :
    uniformMean (fun _ : ι => X) = X := by
  have ne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
  rw [uniformMean, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem uniformMean_add {ι A : Type*} [Fintype ι] [AddCommMonoid A] [Module ℂ A]
    (f g : ι → A) :
    uniformMean (fun i => f i + g i) = uniformMean f + uniformMean g := by
  simp only [uniformMean, Finset.sum_add_distrib, smul_add]

theorem uniformMean_smul {ι A : Type*} [Fintype ι] [AddCommMonoid A] [Module ℂ A]
    (c : ℂ) (f : ι → A) :
    uniformMean (fun i => c • f i) = c • uniformMean f := by
  simp only [uniformMean, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem uniformMean_left {ι : Type*} [Fintype ι] {d : Nat}
    (X : Mat d) (f : ι → Mat d) :
    uniformMean (fun i => X * f i) = X * uniformMean f := by
  simp only [uniformMean, Matrix.mul_smul, ← Matrix.mul_sum]

theorem uniformMean_right {ι : Type*} [Fintype ι] {d : Nat}
    (X : Mat d) (f : ι → Mat d) :
    uniformMean (fun i => f i * X) = uniformMean f * X := by
  simp only [uniformMean, Matrix.smul_mul, ← Matrix.sum_mul]

theorem uniformMean_trace {ι : Type*} [Fintype ι] {d : Nat} (f : ι → Mat d) :
    uniformMean (fun i => (f i).trace) = (uniformMean f).trace := by
  simp only [uniformMean, Matrix.trace_sum, Matrix.trace_smul]

theorem uniformMean_comm {ι κ A : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid A] [Module ℂ A]
    (f : ι → κ → A) :
    uniformMean (fun i => uniformMean (f i)) =
      uniformMean (fun j => uniformMean (fun i => f i j)) := by
  simp only [uniformMean, ← Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)), mul_comm]

theorem uniformMean_sum {ι κ A : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid A] [Module ℂ A]
    (f : ι → κ → A) :
    uniformMean (fun i => ∑ j, f i j) = ∑ j, uniformMean (fun i => f i j) := by
  simp only [uniformMean, ← Finset.smul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]

theorem uniformMean_eq_selection {k d : Nat} (f : (Fin k → Fin 3) → Mat d) :
    uniformMean f = averageMatrix f := by
  simp [uniformMean, averageMatrix]

theorem uniformMean_ternary {A : Type*} [AddCommMonoid A] [Module ℂ A] (f : Fin 3 → A) :
    uniformMean f = (3 : ℂ)⁻¹ • ∑ a, f a := by
  simp [uniformMean]

theorem uniformMean_split {k : Nat} {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (f : (Fin (k + 1) → Fin 3) → A) :
    uniformMean f = uniformMean (fun tail : Fin k → Fin 3 =>
      uniformMean (fun a : Fin 3 => f (Fin.cons a tail))) := by
  have split : ∑ j, f j = ∑ tail : Fin k → Fin 3, ∑ a : Fin 3, f (Fin.cons a tail) := by
    calc
      _ = ∑ uv : Fin 3 × (Fin k → Fin 3), f (Fin.cons uv.1 uv.2) :=
        ((Fin.consEquiv fun _ : Fin (k + 1) => Fin 3).sum_comp f).symm
      _ = _ := Fintype.sum_prod_type_right _
  simp only [uniformMean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    split, ← Finset.smul_sum, smul_smul, pow_succ]
  push_cast
  rw [mul_inv_rev]
  rw [mul_comm]

end TernarySelected
