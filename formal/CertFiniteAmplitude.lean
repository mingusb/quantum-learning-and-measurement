import CertFiniteIterate

/-!
# One measured amplitude as a linear function of the device Choi operator
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

def deviceMatrix (C : Mat (D × D)) (r : Ket D) : Mat D :=
  Matrix.of fun a b => ∑ i, ∑ j, r i * conj (r j) * C (a,b) (i,j)

theorem amplitude_entry (A : Mat D) (r : Ket D) (a b : D) :
    deviceMatrix (choiOp A) r a b = conj ⟪act (1:Mat D) r, act A r⟫_ℂ * A a b := by
  rw [show act 1 r = r by simp [act],EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  simp only [deviceMatrix,Matrix.of_apply,choiOp,Matrix.vecMulVec_apply,choiKet,
    act,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,
    map_sum,map_mul,starRingEnd_self_apply,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem amplitude_matrix (K : κ → Mat D) (r : Ket D) :
    deviceMatrix (∑ i, choiOp (K i)) r = certAmplitude K 1 r := by
  ext a b : 1
  rw [certAmplitude,Matrix.sum_apply]
  simp only [certOverlap,Matrix.smul_apply,smul_eq_mul,← amplitude_entry,
    deviceMatrix,of_apply,Matrix.sum_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem amplitude_target (hr : ‖r‖ = 1) : deviceMatrix (choiOp 1) r = 1 := by
  ext a b : 1
  rw [amplitude_entry,show act 1 r = r by simp [act],inner_self_eq_norm_sq_to_K,hr,
    RCLike.ofReal_one,one_pow,map_one,one_mul]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.amplitude_entry
#print axioms Phase.Certification.Finite.amplitude_matrix
#print axioms Phase.Certification.Finite.amplitude_target

