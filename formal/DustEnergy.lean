import DustJacobian

/-!
# The second derivative of the quadratic area loss is the squared impulse
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {E : ℝ → ℂ}

def energy (E : ℝ → ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t, (t-s)*‖impulse E s‖^2
def deficit (E : ℝ → ℂ) (t : ℝ) := ‖shear E t‖^2/2 - (twice E t).re
def change (E : ℝ → ℂ) (t : ℝ) :=
  (impulse E t * conj (shear E t)).re - (impulse (forcing E (shear E)) t).re

theorem real_deriv {z : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt z a t) :
    HasDerivAt (fun u => (z u).re) a.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem conj_deriv {z : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt z a t) :
    HasDerivAt (fun u => conj (z u)) (conj a) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h

theorem mag_deriv {z : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt z a t) :
    HasDerivAt (fun u => ‖z u‖^2/2) (a * conj (z t)).re t := by
  have he := (real_deriv (h.fun_mul (conj_deriv h))).div_const 2
  simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he
  convert he using 1
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem deficit_rate (he : Continuous E) (t : ℝ) :
    HasDerivAt (deficit E) (change E t) t :=
  (mag_deriv (shear_deriv he t)).fun_sub
    (real_deriv (evolve_deriv he (shear_cont he) t))

theorem change_rate (he : Continuous E) (t : ℝ) :
    HasDerivAt (change E) (‖impulse E t‖^2) t := by
  have h1 := real_deriv ((impulse_deriv he t).fun_mul (conj_deriv (shear_deriv he t)))
  have h2 := real_deriv (impulse_deriv (forcing_continuous he (shear_cont he)) t)
  have h := h1.fun_sub h2
  simp only [Complex.add_re,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  change HasDerivAt (change E) (_+_-_) t at h
  simpa only [forcing,pull,add_sub_cancel_left] using! h

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.real_deriv
#print axioms QuantumLearning.Receiver.Grain.conj_deriv
#print axioms QuantumLearning.Receiver.Grain.mag_deriv
#print axioms QuantumLearning.Receiver.Grain.deficit_rate
#print axioms QuantumLearning.Receiver.Grain.change_rate

