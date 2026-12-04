/-
Copyright (c) 2026 Geoffrey Mboya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Mboya
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Euler derivation of an internally graded algebra

The Euler derivation acts on the homogeneous piece of degree `n`
by natural scalar multiplication by `n`.
-/

@[expose] public section

namespace GradedAlgebra

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable (grading : ℕ → Submodule R A) [GradedAlgebra grading]

/-- The linear operator that scales each homogeneous piece by its degree. -/
def eulerLinear : A →ₗ[R] A :=
  (DirectSum.toModule R ℕ A (fun n => n • (grading n).subtype)).comp
    (DirectSum.decomposeLinearEquiv grading).toLinearMap

theorem eulerLinear_apply_of_mem {n : ℕ} {x : A} (hx : x ∈ grading n) :
    eulerLinear grading x = n • x := by
  unfold eulerLinear
  rw [LinearMap.comp_apply]
  change
    (DirectSum.toModule R ℕ A (fun i => i • (grading i).subtype))
      (DirectSum.decompose grading x) = n • x
  rw [DirectSum.decompose_of_mem grading hx, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof]; simp

end GradedAlgebra

namespace GradedAlgebra

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable (grading : ℕ → Submodule R A) [GradedAlgebra grading]

theorem eulerLinear_leibniz (a b : A) :
    eulerLinear grading (a * b) =
      a * eulerLinear grading b + b * eulerLinear grading a := by
  revert b
  refine DirectSum.Decomposition.inductionOn grading ?_ ?_ ?_ a
  · intro b
    simp
  · rintro i ⟨x, hx⟩ b
    refine DirectSum.Decomposition.inductionOn grading ?_ ?_ ?_ b
    · simp
    · rintro j ⟨y, hy⟩
      change eulerLinear grading (x * y) =
        x * eulerLinear grading y + y * eulerLinear grading x
      rw [eulerLinear_apply_of_mem grading (SetLike.GradedMul.mul_mem hx hy),
        eulerLinear_apply_of_mem grading hy, eulerLinear_apply_of_mem grading hx]
      simp only [nsmul_eq_mul, Nat.cast_add, add_mul]
      ac_rfl
    · intro y z hy hz
      simp only [mul_add, add_mul, map_add, hy, hz]
      ac_rfl
  · intro x y hx hy b
    simp only [add_mul, mul_add, map_add, hx b, hy b]
    ac_rfl

/-- The Euler derivation of an internally naturally graded algebra. -/
def eulerDerivation : Derivation R A A where
  toLinearMap := eulerLinear grading
  map_one_eq_zero' := by
    rw [eulerLinear_apply_of_mem grading (n := 0) (x := 1)
      SetLike.GradedOne.one_mem, zero_nsmul]
  leibniz' a b := by
    simpa only [smul_eq_mul] using eulerLinear_leibniz grading a b

/-- The Euler derivation acts by the degree on each homogeneous component. -/
theorem eulerDerivation_apply_of_mem {n : ℕ} {x : A} (hx : x ∈ grading n) :
    eulerDerivation grading x = n • x :=
  eulerLinear_apply_of_mem grading hx

end GradedAlgebra
