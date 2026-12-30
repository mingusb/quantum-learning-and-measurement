import ReceiverDecisionSignTrain

/-!
# An affine realization of each quadrupole readout
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def apparatus (R : Sensor E Bool) :=
  ∃ (H F : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (f : E → H)
    (c : E → E → ℝ) (M : Instrument H F Bool),
    AffineRun E H f c ∧ (∀ x y, c x y ≤ ‖x-y‖) ∧ ∀ x, R.law x = outcome M (f x)

theorem centered_of_apparatus {R : Sensor E Bool} (h : apparatus.{u} R) : centered R := by
  obtain ⟨H,F,hH,iH,hF,iF,f,c,M,r,hc,he⟩ := h
  intro x d
  simp only [signs,he]
  exact affine_centered r hc M x d

def quadLinear (u : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun := quadrupole u
  map_add' x y := by
    simp only [quadrupole,projection,mul_add,Complex.add_re]
  map_smul' r x := by
    simp only [quadrupole,projection_cartesian,RingHom.id_apply,smul_eq_mul,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

variable {ι : Type*} [Fintype ι]

theorem prescribed {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool) :
    apparatus.{0} (tide_reading hu M) := by
  let r := fun i => (quadLinear (u i)).comp (PiLp.projₗ 1 (𝕜:=ℝ) (fun _ : ι => ℂ) i)
  refine ⟨Qubit,Qubit,_,_,_,_,_,_,implement M,affine_train r Finset.univ,?_,fun _ => rfl⟩
  intro x y
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum (fun i _ => size_limit (hu i) (x i) (y i))

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.centered_of_apparatus
#print axioms QuantumLearning.Receiver.Decision.prescribed

