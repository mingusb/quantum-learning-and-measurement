import ReceiverDecisionChoose

/-!
# A real isometry from a qubit and two amplitudes for each outcome
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


variable {A : Type*} [Fintype A]

def intensity (a b c d : ℝ) (x y : ℝ) :=
  (a*x+b*y)^2 + (c*x+d*y)^2

structure Readout (A : Type*) [Fintype A] where
  a : A → ℝ
  b : A → ℝ
  c : A → ℝ
  d : A → ℝ
  complete : ∀ x y : ℝ, (∑ k, intensity (a k) (b k) (c k) (d k) x y) = x^2 + y^2

def prob (M : Readout A) (t : ℝ) (k : A) :=
  intensity (M.a k) (M.b k) (M.c k) (M.d k) (Real.cos t) (Real.sin t)

theorem normalized (M : Readout A) (t : ℝ) : Law (prob M t) := by
  refine ⟨fun a => add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  rw [show (∑ k, prob M t k) = _ from M.complete (Real.cos t) (Real.sin t)]
  exact Real.cos_sq_add_sin_sq t

def complexMass (a b c d : ℝ) (x y : ℂ) : ℝ :=
  ‖a*x+b*y‖^2 + ‖c*x+d*y‖^2

theorem split_complex (a b c d : ℝ) (x y : ℂ) :
    complexMass a b c d x y =
      intensity a b c d x.re y.re + intensity a b c d x.im y.im := by
  simp only [complexMass,intensity,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem complex_complete (M : Readout A) (x y : ℂ) :
    (∑ k, complexMass (M.a k) (M.b k) (M.c k) (M.d k) x y) = ‖x‖^2 + ‖y‖^2 := by
  simp only [split_complex,Finset.sum_add_distrib,M.complete,Complex.sq_norm,Complex.normSq_apply]
  ring

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.normalized
#print axioms QuantumLearning.Receiver.Decision.split_complex
#print axioms QuantumLearning.Receiver.Decision.complex_complete

