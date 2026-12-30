import DustFocusLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A trace-free tide with fixed axes. Both solutions remain regular through π/3. -/

open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator Real

noncomputable section
namespace QuantumLearning.PaperWitness.Focusing

open Receiver.Grain Receiver.Grain.Focus

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

abbrev Plane := Receiver.Grain.Focus.Mat
def T : ℝ := π/3
def axis (b : Bool) : Plane := if b then !![0,0;0,1] else !![1,0;0,0]
def R (b : Bool) := axis b - axis (!b)
def K (_ : ℝ) : Plane := 0
def F (_ : ℝ) := R false
def J (b : Bool) (t : ℝ) := Real.cosh t • axis b + Real.cos t • axis (!b)
def V (b : Bool) (t : ℝ) := Real.sinh t • axis b + (-Real.sin t) • axis (!b)

theorem duration : 0 < T := by unfold T; positivity

theorem nonzero : ∃ t ∈ Icc 0 T, F t ≠ 0 := by
  refine ⟨0, left_mem_Icc.mpr duration.le, ?_⟩
  intro h
  have e := congrArg (fun A : Plane => A 0 0) h
  norm_num [F,R,axis] at e

theorem traceless (t : ℝ) (_ : t ∈ Icc 0 T) : trace (F t) = 0 := by
  norm_num [F,R,axis,Matrix.trace,Fin.sum_univ_two]

theorem initial (b : Bool) : J b 0 = 1 := by
  cases b <;> simp [← Matrix.ext_iff,Fin.forall_fin_two,J,axis]

theorem symmetric (b : Bool) : (R b)ᵀ = R b := by
  apply Matrix.ext_iff.mp
  cases b <;> simp [Fin.forall_fin_two,R,axis]

theorem regular (b : Bool) (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < (J b t).det := by
  have h : 0 < Real.cos t := by
    apply Real.cos_pos_of_mem_Ioo
    unfold T at ht
    constructor <;> linarith [ht.1,ht.2,Real.pi_pos]
  cases b <;> simp [J,axis,Matrix.det_fin_two]
  · exact mul_pos (Real.cosh_pos t) h
  · exact mul_pos h (Real.cosh_pos t)

theorem velocity (b : Bool) (t : ℝ) : HasDerivAt (J b) (V b t) t :=
  ((Real.hasDerivAt_cosh t).smul_const (axis b)).add
    ((Real.hasDerivAt_cos t).smul_const (axis (!b)))

theorem acceleration (b : Bool) (t : ℝ) : HasDerivAt (V b) (R b * J b t) t := by
  have he : R b * J b t = Real.cosh t • axis b + (-Real.cos t) • axis (!b) := by
    cases b <;> simp [R,J,axis]
  rw [he]
  exact ((Real.hasDerivAt_sinh t).smul_const (axis b)).add
    ((Real.hasDerivAt_sin t).neg.smul_const (axis (!b)))

def free : Focus.Path T 0 K where
  J _ := 1
  V _ := 0
  init := rfl
  speed := rfl
  parity := by simp
  tidal _ _ := by simp [K]
  smooth := continuousOn_const
  regular _ _ := by simp
  velocity t _ := hasDerivAt_const _ _
  acceleration t _ := by simp only [K,zero_mul]; exact hasDerivAt_const _ _

def driven (b : Bool) {L : ℝ → Plane} (h : ∀ t, L t = R b) : Focus.Path T 0 L where
  J := J b
  V := V b
  init := initial b
  speed := by simp [V]
  parity := by simp
  tidal t _ := by rw [h]; exact symmetric b
  smooth := by rw [show L = fun _ => R b from funext h]; exact continuousOn_const
  regular := regular b
  velocity t _ := velocity b t
  acceleration t _ := by rw [h]; exact acceleration b t

def plus : Focus.Path T 0 (K+F) := driven false (fun _ => by simp [K,F])
def minus : Focus.Path T 0 (K-F) := driven true (fun _ => by simp [K,F,R])

theorem isotropic : Isotropic free := fun _ _ => ⟨1, by simp [free]⟩

/-- Select the unit disk inside the radius-two sampling disk. -/
def contact : ℂ → ℝ := (reference 1).indicator (fun _ => 1)

theorem admissible (z : ℂ) : contact z ∈ Icc (0:ℝ) 1 := by
  by_cases hz : z ∈ reference 1 <;> simp [contact,hz]

theorem integrable : Integrable contact :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (measure_closedBall_lt_top.ne))

theorem area : (∫ z, contact z) = π := by
  rw [contact,reference,integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,
    disk_area (by norm_num : (0:ℝ) ≤ 1)]
  norm_num

theorem enclosed_diagonal (A : Plane) (h₀ : 1/2 ≤ A 0 0) (h₁ : 1/2 ≤ A 1 1)
    (h₀₁ : A 0 1 = 0) (h₁₀ : A 1 0 = 0) : Includes 2 contact A 0 := by
  intro z hz
  rw [add_zero]
  apply Set.indicator_of_notMem
  intro hin
  have coord : (action A z).re = A 0 0 * z.re ∧ (action A z).im = A 1 1 * z.im := by
    simp [action,Matrix.toLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Complex.coe_basisOneI,Complex.coe_basisOneI_repr,h₀₁,h₁₀]
  have component (a x : ℝ) (ha : 1/2 ≤ a) : x*x ≤ 4*(a*x*(a*x)) := by
    have hb : 1 ≤ 4*(a*a) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hb (mul_self_nonneg x)]
  have lower : ‖z‖^2 ≤ 4*‖action A z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply,
      coord.1,coord.2]
    linarith only [component _ z.re h₀,component _ z.im h₁]
  apply hz
  rw [reference_member] at hin ⊢
  nlinarith only [lower,hin,norm_nonneg (action A z)]

theorem free_included : Includes 2 contact (free.J T) 0 := by
  apply enclosed_diagonal <;> norm_num [free]

theorem driven_included (b : Bool) : Includes 2 contact (J b T) 0 := by
  have hc : Real.cos T = 1/2 := Real.cos_pi_div_three
  have hh : 2⁻¹ ≤ Real.cosh T := by linarith [Real.one_le_cosh T]
  cases b <;> apply enclosed_diagonal <;> simp [J,axis,hc,hh]

theorem baseline : probability 2 contact (free.J T) 0 = 1/4 := by
  rw [affine (by norm_num) integrable (free.regular T (right_mem_Icc.mpr duration.le))
    free_included,area]
  simp only [free,Matrix.det_one,div_one]
  have hp := Real.pi_pos
  field_simp
  ring

theorem geometric_mean : 1/4 < Real.sqrt (probability 2 contact (plus.J T) 0 *
    probability 2 contact (minus.J T) 0) := by
  rw [← baseline]
  exact focusing free plus minus duration nonzero (by norm_num) integrable
    (area.symm ▸ Real.pi_pos) free_included (driven_included false) (driven_included true)

theorem each_probability : 1/4 < probability 2 contact (plus.J T) 0 ∧
    1/4 < probability 2 contact (minus.J T) 0 := by
  rw [← baseline]
  exact both_increase free plus minus duration nonzero isotropic traceless (by norm_num)
    integrable (area.symm ▸ Real.pi_pos) free_included (driven_included false)
    (driven_included true)

#print axioms duration
#print axioms nonzero
#print axioms traceless
#print axioms initial
#print axioms symmetric
#print axioms regular
#print axioms velocity
#print axioms acceleration
#print axioms isotropic
#print axioms admissible
#print axioms integrable
#print axioms area
#print axioms enclosed_diagonal
#print axioms free_included
#print axioms driven_included
#print axioms baseline
#print axioms geometric_mean
#print axioms each_probability

end QuantumLearning.PaperWitness.Focusing
