import ReceiverSkySpinEvolution

/-!
# The Hamiltonian exposure on any incoming state with its exact charge
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

theorem branches_zero (v : Qubit) : branches 0 v = v := by
  apply qubit_ext <;> simp [branches,ket_zero,ket_one,tone_zero]

theorem branches_global (x : ℝ) (v : Qubit) :
    branches x v = tone (-x) • shift (tone (2*x)) v := by
  apply qubit_ext
  · rw [branches,ket_zero,PiLp.smul_apply,smul_eq_mul,shift_action,ket_zero]
  · rw [branches,ket_one,PiLp.smul_apply,smul_eq_mul,shift_action,ket_one,
      ← mul_assoc,← tone_add,show -x+2*x=x by ring]

variable {E : Type*}

def branchSegment (f : E → Qubit) (r : E → ℝ) : Segment E Qubit where
  time := 1
  duration := zero_le_one
  energy x _ := branchEnergy (r x)
  symmetry x _ _ := branch_symm _
  state x t := branches (r x*t) (f x)
  solution _ _ _ := branch_derivative _ _ _
  rate x y _ := |r x-r y|
  smooth _ _ := continuous_const
  bound x y _ _ v hv := by rw [branch_distance,hv,mul_one]

theorem charge_branch {f : E → Qubit} {c : E → E → ℝ} (h : Run E Qubit f c)
    (r : E → ℝ) :
    Run E Qubit (fun x => branches (r x) (f x)) (fun x y => c x y + |r x-r y|) := by
  have h₀ : Run E Qubit (fun x => (branchSegment f r).state x 0) c := by
    simpa only [branchSegment,mul_zero,branches_zero] using h
  simpa [branchSegment,cost,intervalIntegral.integral_const] using
    Run.expose (branchSegment f r) h₀

def spinState (w t : ℝ) :=
  plusMinus (branches t (mixGate (Real.sin (2*beta w)) (Real.cos (2*beta w))
    (branches (2*t) (rotated (beta w)))))

theorem spin_phase (w t : ℝ) :
    spinState w t = (tone (-t)*tone (-(2*t))) • plusMinus (interleaved w (tone (2*t))) := by
  have h : tone (2*(2*t)) = (tone (2*t))^2 := by
    rw [two_mul (2*t),tone_add,pow_two]
  simp only [spinState,branches_global,h,map_smul,smul_smul,interleaved,twoWindows,rotated]

theorem spin_output (a t : ℝ) :
    ‖(spinState (crest a) t) 0‖^2 = arcP a (tone (2*t)) := by
  rw [spin_phase,PiLp.smul_apply,smul_eq_mul,norm_mul,norm_mul,tone_unit,tone_unit,
    one_mul,one_mul]
  rfl

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.branches_zero
#print axioms QuantumLearning.Receiver.Decision.Sky.branches_global
#print axioms QuantumLearning.Receiver.Decision.Sky.charge_branch
#print axioms QuantumLearning.Receiver.Decision.Sky.spin_phase
#print axioms QuantumLearning.Receiver.Decision.Sky.spin_output
