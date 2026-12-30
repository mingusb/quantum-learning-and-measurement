import ReceiverSkyGridTest

/-!
# Recovering one coefficient while allowing all the others to vary
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open Drift

def mixTrace {n : ℕ} (v : Fin n → Vector15) (a : Fin n → ℂ) : Trace15 :=
  fun j => ∑ i, a i * encoded (v i) j

def skySystem : SourceBook 12 →ₗ[ℂ] Trace15 where
  toFun p := mixTrace gridCentres p.1 + mixTrace basisDrift p.2
  map_add' := by
    intro a b
    ext j
    simp [mixTrace,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c a
    funext j
    simp [mixTrace,mul_add,Finset.mul_sum,mul_assoc]

theorem respond_sum {n : ℕ} (w : Vector15) (v : Fin n → Vector15) (a : Fin n → ℂ) :
    gridResponse w (mixTrace v a) = ∑ i, a i * gridResponse w (encoded (v i)) := by
  simp only [gridResponse,mixTrace,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem respond_add (w : Vector15) (u v : Trace15) :
    gridResponse w (u + v) = gridResponse w u + gridResponse w v := by
  simp [gridResponse,mul_add,Finset.sum_add_distrib]

theorem extract_one (t : Fin 12) (w : Vector15) (h : dualOK t w) (a : SourceBook 12) :
    gridResponse w (skySystem a) = a.1 t * coord pivot := by
  change gridResponse w (mixTrace gridCentres a.1 + mixTrace basisDrift a.2) = _
  rw [respond_add,respond_sum,respond_sum]
  simp [reads_target t w h,cancels_drift t w h]

theorem quadratic_only (b : Fin 3 → ℂ) (j : Fin 15) :
    skySystem (0,b) j = b 0 + b 1*j.val + b 2*(j.val:ℂ)^2 := by
  simp [skySystem,mixTrace,encoded,basisDrift,Fin.sum_univ_succ]
  ring

theorem quadratic_injective : Function.Injective (fun c => skySystem (0,c)) := by
  intro a b h
  change skySystem (0,a) = skySystem (0,b) at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  norm_num [quadratic_only] at h0 h1 h2
  funext i
  fin_cases i <;> norm_num
  · exact h0
  · linear_combination -3/2*h0 + 2*h1 - h2/2
  · linear_combination h0/2 - h1 + h2/2

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.respond_sum
#print axioms QuantumLearning.Receiver.Decision.Sky.respond_add
#print axioms QuantumLearning.Receiver.Decision.Sky.extract_one
#print axioms QuantumLearning.Receiver.Decision.Sky.quadratic_only
#print axioms QuantumLearning.Receiver.Decision.Sky.quadratic_injective
