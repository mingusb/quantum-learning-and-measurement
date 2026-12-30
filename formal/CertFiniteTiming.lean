import CertFiniteDefect

/-!
# The rejection probability averaged over the readout time and signal basis state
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

variable {C : Mat (D × D)} {ε : ℝ} {t : ℕ}

def timeMean (M : Mat J) (t : ℕ) :=
  ((∑ j ∈ Finset.range t, (1-M^(j+1)).trace.re) / (t:ℝ)) / (2 * dim J)

theorem time_law (hk : ∑ i, (K i)ᴴ*K i = 1) (hr : ‖r‖ = 1)
    (hv : Vᴴ*V=1) (t : ℕ) :
    (∑ j ∈ Finset.range t, ∑ i, rejectAt K r V i (j+1)) / ((t:ℝ) * dim J) =
       timeMean (blockMatrix (∑ i,choiOp (K i)) r V) t := by
  simp only [reject_formula hk hr hv,← Finset.sum_div,← Complex.re_sum,timeMean,
    blockMatrix,amplitude_matrix,register,Matrix.trace,Matrix.diag_apply]
  ring

theorem time_lower {M : Mat D} (hc : ‖M‖ ≤ 1) (ht : 0 < t) :
    min 1 (((t:ℝ)*‖1-M‖)^2) / (64 * dim D) ≤ timeMean M t := by
  have hh := power_average hc ht
  refine le_trans ?_ (div_le_div_of_nonneg_right hh
    (by unfold dim; positivity : 0 ≤ 2 * dim D))
  exact le_of_eq (by ring)

theorem time_nonneg (hc : Channel C) (hr : ‖r‖ = 1) (hv : Vᴴ*V=1) (ht : 0 < t) :
    0 ≤ timeMean (blockMatrix C r V) t := by
  exact le_trans (by unfold dim; positivity) (time_lower (block_contract hc hr hv) ht)

theorem time_success (hr : ‖r‖ = 1) (hv : Vᴴ*V=1) (t : ℕ) :
    timeMean (blockMatrix (choiOp 1) r V) t = 0 := by
  simp [timeMean,blockMatrix,amplitude_target hr,hv]

end Phase.Certification.Finite

#print axioms Phase.Certification.Finite.time_law
#print axioms Phase.Certification.Finite.time_lower
#print axioms Phase.Certification.Finite.time_nonneg
#print axioms Phase.Certification.Finite.time_success

