import LearnBridgeForcing

/-!
# Linear term and exact driven equations for finite amplitude changes
-/

open MeasureTheory Set Filter
open scoped ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F Y Z R : ℝ → Op H} {a b r t x y : ℝ}

def pulse (F : ℝ → Op H) (x : ℝ) := fun t => x • F t

omit [CompleteSpace H] in
theorem Generator.pulsed (h : Generator F a) (x : ℝ) :
    Generator (Volterra.pulse F x) (|x| *a) where
  measurable := h.measurable.const_smul x
  limited t := by
    rw [Volterra.pulse,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.limited _) (abs_nonneg _)

theorem Skew.pulse (h : Skew F) (x : ℝ) : Skew (Volterra.pulse F x) := by
  intro t
  rw [Volterra.pulse,star_smul,star_trivial,h,smul_neg]

def sol (F : ℝ → Op H) (x : ℝ) := evolve (pulse F x) 0
def shift (F : ℝ → Op H) (x : ℝ) (t : ℝ) := sol F x t - 1
def lead (F : ℝ → Op H) (t : ℝ) := ∫ u in Ico 0 t, F u

def changeTail (F : ℝ → Op H) (x y t : ℝ) :=
  sol F y t - sol F x t - (y-x) • lead F t

def changeDrive (F : ℝ → Op H) (x y t : ℝ) :=
  pulse F y t * sol F y t - pulse F x t * sol F x t - (y-x) • F t

omit [CompleteSpace H] in
theorem Generator.integrableOn (h : Generator F a) (r : ℝ) : IntegrableOn F (Ico 0 r) := by
  simpa only [iter_zero,mul_one] using h.integrable 0 r 0

omit [CompleteSpace H] in
theorem Generator.lead_continuous (h : Generator F a) : Continuous (lead F) := by
  simpa only [show iter F 0 1 = lead F by
    funext t
    simp [iter,lead]] using h.iter_continuous 0 1

set_option maxHeartbeats 60000 in
theorem Generator.change_continuous (h : Generator F a) (x y r : ℝ) :
    ContinuousOn (changeTail F x y) (Icc 0 r) :=
  (((h.pulsed y).evolution r).sub ((h.pulsed x).evolution r)).sub
    ((continuousOn_const (c := y-x)).smul h.lead_continuous.continuousOn)

theorem Generator.change_integrable (h : Generator F a) (x y r : ℝ) :
    IntegrableOn (changeDrive F x y) (Ico 0 r) :=
  (((h.pulsed y).drive r).sub ((h.pulsed x).drive r)).sub
    ((h.integrableOn r).smul (y-x))

theorem Generator.change_eq (h : Generator F a) (x y : ℝ) (ht : 0 ≤ t) :
    (∫ u in Ico 0 t, changeDrive F x y u) = changeTail F x y t := by
  unfold changeDrive changeTail sol
  rw [integral_sub (g := fun t => (y-x) • F t) (f := fun u => pulse F y u * evolve (pulse F y) 0 u -
        pulse F x u * evolve (pulse F x) 0 u)
      (((h.pulsed y).drive t).sub ((h.pulsed x).drive t)) ((h.integrableOn t).smul (y-x)),
    integral_sub ((h.pulsed y).drive t) ((h.pulsed x).drive t),
    (h.pulsed y).integral_eq ht,(h.pulsed x).integral_eq ht,
    sub_sub_sub_cancel_right,integral_smul]
  rfl

omit [CompleteSpace H] in
theorem change_algebra (F : ℝ → Op H) (x y t : ℝ) :
    changeDrive F x y t - pulse F y t * changeTail F x y t =
      (y-x) • (F t * (shift F x t + y • lead F t)) := by
  simp only [changeDrive,pulse,changeTail,shift,smul_mul_assoc,mul_sub,mul_add,
    mul_one,mul_smul_comm,sub_smul,smul_sub,smul_add]
  abel

theorem Generator.sol_zero (h : Generator F a) (ht : 0 ≤ t) : sol F 0 t = 1 := by
  have he := (h.pulsed 0).integral_eq ht
  simp only [pulse,zero_smul,zero_mul,integral_zero] at he
  exact sub_eq_zero.mp he.symm

#print axioms Generator.change_eq
#print axioms change_algebra

end QuantumLearning.Control.Volterra
