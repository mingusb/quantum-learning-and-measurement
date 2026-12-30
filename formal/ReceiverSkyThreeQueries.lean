import ReceiverSkyPhaseArcs

/-!
# The dimension-independent limit for three uses of one phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

variable {E F H K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A fixed complex linear map before or after a phase use can be absorbed
into these two coefficients. Only the final event probability is constrained. -/
def phaseUse (L R : E →ₗ[ℂ] F) (z : ℂ) (v : E) := L v+z • R v

def queryProbability (x : E) (A B : E →ₗ[ℂ] F) (C D : F →ₗ[ℂ] H)
    (U V : H →ₗ[ℂ] K) (z : ℂ) :=
  ‖phaseUse U V z (phaseUse C D z (phaseUse A B z x))‖^2

theorem query_shadow (x : E) (A B : E →ₗ[ℂ] F) (C D : F →ₗ[ℂ] H)
    (U V : H →ₗ[ℂ] K) : cubeShadow (queryProbability x A B C D U V) := by
  let a := C (A x)
  let b := C (B x)+D (A x)
  let c := D (B x)
  have ht (z : ℂ) :
      phaseUse C D z (phaseUse A B z x) = a+z • b+z^2 • c := by
    unfold phaseUse a b c
    simp only [map_add,map_smul,smul_add,smul_smul,pow_two]
    abel
  have he : queryProbability x A B C D U V = fun z =>
      ‖powers3 (U a) (U b+V a) (U c+V b) (V c) z‖^2 := by
    funext z
    rw [queryProbability,ht,powers3,phaseUse]
    have h : z*z^2=z^3 := by ring
    simp only [map_add,map_smul,smul_add,smul_smul,h,← pow_two]
    congr 2
    abel
  rw [he]
  exact powers3_shadow _ _ _ _

theorem three_query_bound (x : E) (A B : E →ₗ[ℂ] F) (C D : F →ₗ[ℂ] H)
    (U V : H →ₗ[ℂ] K) {a p : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hb : unitProbability (queryProbability x A B C D U V))
    (hp : separatesArcs a (queryProbability x A B C D U V) p) :
    p ≤ (1+ripple (crest a) a)/2 :=
  arc_upper ha hu hb (query_shadow _ _ _ _ _ _ _) hp

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.query_shadow
#print axioms QuantumLearning.Receiver.Decision.Sky.three_query_bound
