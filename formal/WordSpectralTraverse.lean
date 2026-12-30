import WordSpectralLine

/-!
# Interpolating every active call up to output phase
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}

variable (P : Pair U V) {a : n → ℝ}

theorem along_start (hq : Qᴴ * Q = 1) : along U Q a (-1/2) = U := by
  have h : (diagonal (fun _ : n => (1:ℂ))) = 1 := Matrix.diagonal_one
  simp only [along,neg_div,neg_add_cancel,mul_zero,phase_zero,h,Matrix.mul_one,
    Matrix.mul_assoc,mul_eq_one_comm.mp hq]

theorem Pair.along_end (hu : Uᴴ * U = 1) (ha : ∀ j, P.e j = phase (a j)) :
    along U P.basis a (1/2) = P.turn • V := by
  have hd : (fun j => phase (a j * ((1:ℝ)/2 + 1/2))) = P.e := funext fun j => by
    rw [show (1:ℝ)/2 + 1/2 = 1 by ring,mul_one,ha]
  rw [along,hd,← P.diag,Matrix.mul_assoc (U * P.basis),Matrix.mul_assoc _ P.basis P.basisᴴ,
    mul_eq_one_comm.mp P.unit,Matrix.mul_one,← Matrix.mul_assoc,
    Matrix.mul_assoc U P.basis P.basisᴴ,mul_eq_one_comm.mp P.unit,
    Matrix.mul_one,← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]

theorem Pair.traverse (hu : Uᴴ * U = 1) :
    ∃ f : ℝ → Mat n, f (-1/2) = U ∧ (P.b < π/2 → f (1/2) = P.turn • V) ∧
      (∀ t, (f t)ᴴ * f t = 1) ∧ ∀ j k, Band P.b (fun t => f t j k) := by
  by_cases h : P.b < π/2
  · obtain ⟨a,ha,he⟩ := P.line h
    exact ⟨along U P.basis a,along_start P.unit,fun _ => P.along_end hu he,
      along_valid hu P.unit,along_band ha⟩
  exact ⟨fun _ => U,rfl,fun hh => False.elim (h hh),fun _ => hu,
    fun j k => (constant_band (U j k)).mono P.pos⟩

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.along_start
#print axioms QuantumLearning.WordSpectral.Pair.along_end
#print axioms QuantumLearning.WordSpectral.Pair.traverse

