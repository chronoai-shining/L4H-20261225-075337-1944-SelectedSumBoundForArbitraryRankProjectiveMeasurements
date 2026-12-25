import TernarySettingPowers

open scoped BigOperators

namespace TernarySelected

theorem sum_selections_at {k : Nat} {R : Type*} [AddCommMonoid R]
    (i : Fin (k + 1)) (f : (Fin (k + 1) → Fin 3) → R) :
    ∑ j, f j = ∑ tail : Fin k → Fin 3, ∑ a : Fin 3, f (Fin.insertNth (α := fun _ => Fin 3) i a tail) := by
  calc
    _ = ∑ u : Fin 3 × (Fin k → Fin 3), f (Fin.insertNth (α := fun _ => Fin 3) i u.1 u.2) := by
      exact ((Fin.insertNthEquiv (fun _ : Fin (k + 1) => Fin 3) i).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type_right _

private theorem select_other {k : Nat} (i s : Fin (k + 1)) (hs : s ≠ i)
    (tail : Fin k → Fin 3) (a : Fin 3) :
    Fin.insertNth (α := fun _ => Fin 3) i a tail s = Fin.insertNth (α := fun _ => Fin 3) i (0 : Fin 3) tail s := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hs
  simp only [Fin.insertNth_apply_succAbove]

theorem trace_average_zero_one_occurrence {k d : Nat}
    (P : dfKUMTuple (k + 1) 3 d) (complete : ∀ i, ∑ a, P i a = 1)
    (i : Fin (k + 1)) (before after : List (Fin (k + 1)))
    (bef : i ∉ before) (aft : i ∉ after) :
    ∑ j : Fin (k + 1) → Fin 3,
        (((before ++ i :: after).map (fun s => single (P s) (j s))).prod).trace = 0 := by
  rw [sum_selections_at i]
  apply Finset.sum_eq_zero
  intro trail _
  let left := (before.map (fun s => single (P s) (Fin.insertNth (α := fun _ => Fin 3) i (0 : Fin 3) trail s))).prod
  let right := (after.map (fun s => single (P s) (Fin.insertNth (α := fun _ => Fin 3) i (0 : Fin 3) trail s))).prod
  have expanded (a : Fin 3) :
      (((before ++ i :: after).map (fun s => single (P s) (Fin.insertNth (α := fun _ => Fin 3) i a trail s))).prod).trace =
        (left * (single (P i) a * right)).trace := by
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, Fin.insertNth_apply_same]
    congr 2
    · apply congrArg List.prod
      apply List.map_congr_left
      intro s hs
      rw [select_other i s (by rintro rfl; exact bef hs)]
    · congr 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro s hs
      rw [select_other i s (by rintro rfl; exact aft hs)]
  simp_rw [expanded]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, sum_single (P i) (complete i),
    Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]

end TernarySelected
