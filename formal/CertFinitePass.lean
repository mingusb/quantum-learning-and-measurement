import CertFiniteFlag

/-!
# One forward call with no postselection and no retained flag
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

def resets (D : Type) (u : J) : Aux D → Lab J :=
  Sum.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr u)

def oneCall (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (o : Aux D → Lab J)
    (ρ : Mat (Lab J)) : Mat (Lab J) :=
  channelMap (decoder o (encode r V))
    (channelMap (fun i => flagged (K i)) (encode r V * ρ * (encode r V)ᴴ))

theorem oneCall_state (hk : ∑ i, (K i)ᴴ*K i = 1) (hr : ‖r‖ = 1)
    (hv : Vᴴ*V=1) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (o : Aux D → Lab J) :
    (oneCall K r V o ρ).PosSemidef ∧ (oneCall K r V o ρ).trace = 1 := by
  have he := encode_unit hr hv
  refine ⟨channelMap_positive _ (channelMap_positive _ (hp.mul_mul_conjTranspose_same _)),?_⟩
  rw [oneCall,channelMap_trace (decode_complete o he),channelMap_trace (flag_family hk),
    trace_mul_cycle,he,Matrix.one_mul,ht]

theorem oneCall_off (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (o : Aux D → Lab J)
    (ρ : Mat (Lab J)) (i : J) :
    oneCall K r V o ρ (.inr i) (.inl ()) =
      ∑ j, (((encode r V)ᴴ * (flagged (K j) * encode r V)) *
        ρ * ((encode r V)ᴴ * (flagged (K j) * encode r V))ᴴ) (.inr i) (.inl ()) := by
  rw [oneCall,decoder_off o (by simp),channelMap,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.oneCall_state
#print axioms Phase.Certification.Finite.oneCall_off

