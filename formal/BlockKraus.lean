import BlockBell

/-!
# Passing from completely positive instruments to Kraus families

A finite-dimensional instrument is described by complex linear maps.
Complete positivity is tested on arbitrary reference spaces. We obtain
matrix representatives with a shared finite Kraus index, and recover the
completeness condition from preservation of total trace.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u

namespace Last

variable {M N R : Type u} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype R] [DecidableEq R]

def amplify (φ : Mat M →ₗ[ℂ] Mat N) (ρ : Mat (M × R)) : Mat (N × R) :=
  Matrix.of fun i j => φ (Matrix.of fun a b => ρ (a, i.2) (b, j.2)) i.1 j.1

def CP (φ : Mat M →ₗ[ℂ] Mat N) : Prop :=
  ∀ (R : Type u) [Fintype R] [DecidableEq R] (ρ : Mat (M × R)), 0 ≤ ρ → 0 ≤ amplify φ ρ

def choi (φ : Mat M →ₗ[ℂ] Mat N) : Mat (N × M) :=
  Matrix.of fun i j => φ (e i.2 j.2) i.1 j.1

omit [Fintype N] [DecidableEq N] in
theorem CP.choi_nonneg {φ : Mat M →ₗ[ℂ] Mat N} (h : CP φ) : 0 ≤ choi φ := by
  let ρ := vecMulVec (equalVec M) (star (equalVec M))
  have he : amplify φ ρ = choi φ := by
    have hu (p q : M) : Matrix.of (fun a b => ρ (a, p) (b, q)) = e p q := by
      ext a b
      change equalVec M (a, p) * star (equalVec M (b, q)) = e p q a b
      simp [equalVec, e, single_apply, ite_and, mul_ite]
      split_ifs <;> grind
    ext i j
    rw [amplify, choi, of_apply, of_apply, hu]
  exact he ▸ h M ρ (Matrix.posSemidef_vecMulVec_self_star _).nonneg

def slice (Y : Mat (N × M)) (z : N × M) : Matrix N M ℂ :=
  Matrix.of fun b p => Y (b, p) z

omit [DecidableEq M] [DecidableEq N] in
private theorem slice_action (Y : Mat (N × M)) (ρ : Mat M) (b c : N) :
    instrument (slice Y) ρ b c =
      ∑ p, ∑ q, (Y * Yᴴ) (b, p) (c, q) * ρ p q := by
  have hh (z : N × M) : (slice Y z * ρ * (slice Y z)ᴴ) b c =
      ∑ p, ∑ q, (Y (b, p) z * star (Y (c, q) z)) * ρ p q := by
    simp only [slice, Matrix.mul_apply, conjTranspose_apply, of_apply, Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp only [instrument, Matrix.sum_apply, hh, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem CP.kraus {φ : Mat M →ₗ[ℂ] Mat N} (h : CP φ) :
    ∃ K : N × M → Matrix N M ℂ, ∀ ρ, φ ρ = instrument K ρ := by
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.choi_nonneg
  have he : Uᴴ * (Uᴴ)ᴴ = choi φ := by rw [hU, star_eq_conjTranspose, conjTranspose_conjTranspose]
  refine ⟨slice Uᴴ, ?_⟩
  intro ρ
  ext b c
  rw [slice_action, he]
  conv_lhs => rw [expand_units ρ]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choi, of_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem cp_instrument {n : ℕ} (φ : Fin n → Mat M →ₗ[ℂ] Mat N) (hp : ∀ b, CP (φ b))
    (ht : ∀ ρ, ∑ b, Matrix.trace (φ b ρ) = Matrix.trace ρ) :
    ∃ K : Fin n → N × M → Matrix N M ℂ,
      (∑ b, ∑ z, (K b z)ᴴ * K b z = 1) ∧ ∀ b ρ, φ b ρ = instrument (K b) ρ := by
  choose K hk using fun b => (hp b).kraus
  refine ⟨K, ?_, hk⟩
  ext i j
  have h := ht (e j i)
  have he (b : Fin n) (z : N × M) :
      Matrix.trace (K b z * e j i * (K b z)ᴴ) = ((K b z)ᴴ * K b z) i j := by
    rw [trace_mul_cycle, e, trace_mul_single, MulOpposite.op_one, one_smul]
  simp only [hk, instrument, trace_sum, he] at h
  have ht₁ : Matrix.trace (e j i) = (1 : Mat M) i j := by
    rw [← one_mul (e j i), e, trace_mul_single, MulOpposite.op_one, one_smul]
  simpa only [Matrix.sum_apply, ht₁] using h

end Last

#print axioms Last.CP.kraus
#print axioms Last.cp_instrument

end QuantumLearning.Block

