import UniformMatrixMean

namespace TernarySelected

private theorem uniformMean_sandwich_outer {ι κ : Type*} [Fintype ι] [Fintype κ] {d : Nat}
    (X : ι → Mat d) (L R : κ → Mat d) :
    uniformMean (fun i => uniformMean (fun j => L j * X i * R j)) =
      uniformMean (fun j => L j * uniformMean X * R j) := by
  rw [uniformMean_comm]
  simp only [uniformMean_right, uniformMean_left]

private theorem uniformMean_sandwich_inner {ι κ : Type*} [Fintype ι] [Fintype κ] {d : Nat}
    (Y : κ → Mat d) (L R : ι → Mat d) :
    uniformMean (fun i => uniformMean (fun j => L i * Y j * R i)) =
      uniformMean (fun i => L i * uniformMean Y * R i) := by
  simp only [uniformMean_right, uniformMean_left]

theorem averaged_cross_two_add {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {d : Nat} (X : ι → Mat d) (Y : κ → Mat d) (A : Mat d)
    (meanX : uniformMean X = 0) (meanY : uniformMean Y = 0) :
    uniformMean (fun i => uniformMean (fun j => (X i + Y j) * A * (X i + Y j) * A)) =
      uniformMean (fun i => X i * A * X i * A) +
      uniformMean (fun j => Y j * A * Y j * A) := by
  have expand (i : ι) (j : κ) :
      (X i + Y j) * A * (X i + Y j) * A =
        X i * A * X i * A + (X i * A) * Y j * A +
        (Y j * A) * X i * A + Y j * A * Y j * A := by noncomm_ring
  simp_rw [expand, uniformMean_add]
  rw [uniformMean_sandwich_inner Y (fun i => X i * A) (fun _ => A),
    uniformMean_sandwich_outer X (fun j => Y j * A) (fun _ => A)]
  simp [meanX, meanY, uniformMean_const]

theorem averaged_cross_three_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {d : Nat} (X : ι → Mat d) (Y : κ → Mat d) (A : Mat d)
    (meanX : uniformMean X = 0) (meanY : uniformMean Y = 0) :
    uniformMean (fun i => uniformMean (fun j => (X i + Y j) ^ 2 * A * (X i + Y j) * A)) =
      uniformMean (fun i => X i ^ 2 * A * X i * A) +
      uniformMean (fun j => Y j ^ 2 * A * Y j * A) := by
  have expand (i : ι) (j : κ) :
      (X i + Y j) ^ 2 * A * (X i + Y j) * A =
        X i ^ 2 * A * X i * A +
        (X i ^ 2 * A) * Y j * A + X i * Y j * (A * X i * A) +
        1 * Y j * (X i * A * X i * A) +
        1 * X i * (Y j * A * Y j * A) + Y j * X i * (A * Y j * A) +
        (Y j ^ 2 * A) * X i * A + Y j ^ 2 * A * Y j * A := by noncomm_ring
  simp_rw [expand, uniformMean_add]
  rw [uniformMean_sandwich_inner Y (fun i => X i ^ 2 * A) (fun _ => A),
    uniformMean_sandwich_inner Y (fun i => X i) (fun i => A * X i * A),
    uniformMean_sandwich_inner Y (fun _ => 1) (fun i => X i * A * X i * A),
    uniformMean_sandwich_outer X (fun _ => 1) (fun j => Y j * A * Y j * A),
    uniformMean_sandwich_outer X Y (fun j => A * Y j * A),
    uniformMean_sandwich_outer X (fun j => Y j ^ 2 * A) (fun _ => A)]
  simp [meanX, meanY, uniformMean_const]

end TernarySelected
