import ReceiverSkyBranchSegment

/-!
# A single qubit achieves the cubic with total charge three
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

variable {E : Type*}

theorem spin_run (r : E → ℝ) (w : ℝ) :
    Run E Qubit (fun x => spinState w (r x)) (fun x y => 3*|r x-r y|) := by
  have hu : ‖rotated (beta w)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [rotated,qubit_norm,ket_zero,ket_one,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.cos_sq_add_sin_sq,one_pow]
  have h₀ := Run.start (E:=E) _ hu
  have h₁ := charge_branch h₀ (fun x => 2*r x)
  have h₂ := Run.control (layerMix (Real.sin_sq_add_cos_sq (2*beta w))) h₁
  have h₃ := charge_branch h₂ r
  have h₄ := Run.control (layerMix (show splitFactor^2+splitFactor^2=1 by
    rw [split_sq];norm_num)) h₃
  refine Run.relax (fun x y => ?_) h₄
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

def componentMap (i : Fin 2) : Qubit →ₗ[ℂ] ℂ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def countBasis : Instrument Qubit ℂ Bool where
  op j := if j then componentMap 1 else componentMap 0
  total x := by
    rw [Fintype.sum_bool,qubit_norm,add_comm]
    rfl

variable [NormedAddCommGroup E]

def paid (r : E → ℝ) := ∀ x y, 3*|r x-r y| ≤ ‖x-y‖

def spinExperiment {r : E → ℝ} (hr : paid r) (a : ℝ) :=
  experiment (Run.relax hr (spin_run r (crest a))) countBasis

theorem spin_law {r : E → ℝ} (hr : paid r) (a : ℝ) (x : E) :
    (spinExperiment hr a).law x false = arcP a (tone (2*r x)) ∧
    (spinExperiment hr a).law x true = 1-arcP a (tone (2*r x)) := by
  have h : (spinExperiment hr a).law x false = arcP a (tone (2*r x)) :=
    spin_output a (r x)
  have hs := ((spinExperiment hr a).normalized x).2
  rw [Fintype.sum_bool,h] at hs
  exact ⟨h,eq_sub_of_add_eq hs⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.spin_run
#print axioms QuantumLearning.Receiver.Decision.Sky.spin_law
