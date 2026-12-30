import ReceiverSkySkySystem
import ReceiverSkyGridRowsA
import ReceiverSkyGridRowsB
import ReceiverSkyGridRowsC

/-!
# Exactly fifteen complex samples suffice for the twelve fixed input shapes
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Drift
open QuantumLearning.Receiver

def dualWeights : Fin 12 → Vector15 :=
  ![dualRow0,dualRow1,dualRow2,dualRow3,dualRow4,dualRow5,dualRow6,dualRow7,dualRow8,dualRow9,dualRow10,dualRow11]

theorem allFilters (t : Fin 12) : dualOK t (dualWeights t) := by
  fin_cases t
  · exact checkedDual0
  · exact checkedDual1
  · exact checkedDual2
  · exact checkedDual3
  · exact checkedDual4
  · exact checkedDual5
  · exact checkedDual6
  · exact checkedDual7
  · exact checkedDual8
  · exact checkedDual9
  · exact checkedDual10
  · exact checkedDual11

def readAmplitude (t : Fin 12) (z : Trace15) :=
  gridResponse (dualWeights t) z / coord pivot

/-- Recover a complex amplitude in the presence of the other eleven
unrestricted complex amplitudes and all three coefficients of the drift. -/
theorem recoverAmplitude (t : Fin 12) (a : SourceBook 12) :
    readAmplitude t (skySystem a) = a.1 t := by
  rw [readAmplitude,extract_one t _ (allFilters t),mul_div_cancel_right₀ _ pivot_ne]

theorem recover_all (a b : SourceBook 12) (h : skySystem a = skySystem b) :
    a.1 = b.1 := by
  funext t
  rw [← recoverAmplitude t a,h,recoverAmplitude]

theorem uniquely_determined : Function.Injective skySystem :=
  recover_injective skySystem quadratic_injective recover_all

theorem exact_grid : Function.Bijective skySystem := by
  refine ⟨uniquely_determined,?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp uniquely_determined
  simp [SourceBook,Trace15,Module.finrank_prod]

theorem fifteen_minimal :
    Function.Bijective skySystem ∧
    ∀ n : ℕ, n < 15 → ∀ L : SourceBook 12 →ₗ[ℂ] (Fin n → ℂ),
      Function.Injective (fun c => L (0,c)) →
      ∃ a b, L a = L b ∧ a.1 ≠ b.1 := by
  refine ⟨exact_grid,?_⟩
  intro n hn L hd
  exact ambiguous_if_short L hd (by simpa using hn)

def readGrid (e : Tape Times) : Trace15 := fun j => e (gridSlot j)

def otherStars (t : Fin 12) (e : Tape Times) :=
  ∃ a : SourceBook 12, a.1 t = 0 ∧ skySystem a = readGrid e

theorem full_background (t : Fin 12) (e : Tape Times) :
    otherStars t e ↔ gridResponse (dualWeights t) (readGrid e) = 0 := by
  obtain ⟨a,ha⟩ := exact_grid.2 (readGrid e)
  rw [← ha,extract_one t _ (allFilters t)]
  constructor
  · rintro ⟨b,hb,hs⟩
    have eq := uniquely_determined (hs.trans ha.symm)
    rw [← eq,hb,zero_mul]
  · intro h
    exact ⟨a,(mul_eq_zero.mp h).resolve_right pivot_ne,ha⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.allFilters
#print axioms QuantumLearning.Receiver.Decision.Sky.recoverAmplitude
#print axioms QuantumLearning.Receiver.Decision.Sky.recover_all
#print axioms QuantumLearning.Receiver.Decision.Sky.uniquely_determined
#print axioms QuantumLearning.Receiver.Decision.Sky.exact_grid
#print axioms QuantumLearning.Receiver.Decision.Sky.fifteen_minimal
#print axioms QuantumLearning.Receiver.Decision.Sky.full_background
