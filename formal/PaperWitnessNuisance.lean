import PaperWitnessResetTest
import ResetBridgeDirections

/-! One shot with probability (3 + x₀)/4 near zero. The second coordinate is a nuisance. -/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Nuisance

open Devices ResetTest CombFactor Reset Reset.Precision StopBridge

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

def circuit (x : E) : Circuit (P 0) := device (x 0) 0
def test (_ : E) : ℂ := 1
def lists : Set (List ℕ) := {[1]}

theorem allowed : Reset.Schedules 1 lists := by
  refine ⟨⟨[1],by simp [lists]⟩,?_,?_⟩ <;> simp [lists]

theorem actual : data circuit test = f := funext fun x => (device_spec (x 0) 0 1).2

theorem derivative (v : E) : HasDerivAt (StopBridge.line v (data circuit test)) (A v) 0 := by
  rw [actual]
  exact surface.slope v

abbrev Outcome := Σ _ : Bool, Unit
def p : Outcome → E → ℝ :=
  StopBridge.independent (Precision.binary (probability 1 (effects true) 1 f))
    (fun _ : Unit => fun _ => 1)

theorem works : Laboratory (portSpace (P 0)) (data circuit test) lists p := by
  rw [actual]
  have hr : Precision.Run (Meter (S 0) f) [1] p :=
    Precision.Run.cons (Meter.phase (u := 1) (effect_cross measurement.1 measurement.2 true)
      (by simp)) Precision.Run.empty
  exact (surface.chosen allowed (by simp [lists]) hr e).1

def statistic (y : Outcome) : ℝ := if y.1 then 4 else 0
def G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j => if j = 0 then 1 else 0

theorem law_near {x : E} (hx : x 0 ∈ Set.Ioo (-1 : ℝ) 1) :
    p ⟨true,()⟩ x = (3+x 0)/4 ∧ p ⟨false,()⟩ x = (1-x 0)/4 := by
  have he : (f x * effects true).trace = (1 + (x 0:ℂ))/2 := by
    rw [f,state,ite_eq_left hx,add_mul,one_mul,smul_mul_assoc,trace_add,trace_smul]
    norm_num [effects,D,Devices.slope,Z,diagonal_mul_diagonal,trace_diagonal,
      Fintype.sum_prod_type,Fintype.sum_bool,Devices.Bit,Complex.real_smul]
    ring
  norm_num [p,StopBridge.independent,chain,Precision.binary,probability,he,Complex.div_re]
  constructor <;> ring

theorem expect {v : E} {t : ℝ} (h : t * v 0 ∈ Set.Ioo (-1 : ℝ) 1) :
    StopBridge.mean statistic (observe v p) t = 3 + t * v 0 := by
  rw [StopBridge.mean,Fintype.sum_sigma,Fintype.sum_bool]
  simp only [Fintype.sum_unique]
  change 4 * p ⟨true,()⟩ (t • v) + 0 * p ⟨false,()⟩ (t • v) = _
  rw [zero_mul,add_zero,(law_near (x := t • v) h).1,Pi.smul_apply,smul_eq_mul]
  ring

theorem calibration : Calibrated p statistic (coordinate G 0) := by
  intro v
  have hg : coordinate G 0 v = v 0 := by
    simp [G,Matrix.mulVec,dotProduct]
  rw [hg]
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (v 0)).const_add 3
  rw [one_mul] at hd
  apply hd.congr_of_eventuallyEq
  have ht : ContinuousAt (fun t : ℝ => t * v 0) 0 := by fun_prop
  have hi : ∀ᶠ t : ℝ in nhds 0, t * v 0 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ht.eventually
      (isOpen_Ioo.mem_nhds (by norm_num : (0:ℝ) * v 0 ∈ Set.Ioo (-1 : ℝ) 1))
  filter_upwards [hi] with t hit
  exact expect hit

def m : Fin 1 → ℝ := fun _ => nominal p statistic
def covariance : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ =>
  ∑ y, p y 0 * (statistic y - nominal p statistic) * (statistic y - nominal p statistic)

theorem mean_value : nominal p statistic = 3 := by
  rw [nominal_eq,expect (v := 0) (t := 0) (by norm_num)]
  norm_num

theorem covariance_value : covariance 0 0 = 3 := by
  have h := law_near (x := 0) (by norm_num)
  rw [covariance,Matrix.of_apply,mean_value,Fintype.sum_sigma,Fintype.sum_bool]
  simp only [Fintype.sum_unique]
  rw [h.1,h.2]
  norm_num [statistic]

theorem joint : Precision.Joint p (fun _ => statistic) m G covariance := by
  refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
  intro i
  rw [Subsingleton.elim i 0]
  exact calibration

theorem rank_one : G.rank = 1 := by
  have h : G * Gᵀ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [G,Matrix.mul_apply,Fin.sum_univ_two]
  refine le_antisymm (G.rank_le_card_height.trans (by simp)) ?_
  have hl := Matrix.rank_mul_le_left G Gᵀ
  rw [h,Matrix.rank_one,Fintype.card_fin] at hl
  exact hl

theorem scalar_response :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → E → ℝ) (Z : ι → ℝ),
      Draw (preset (Receiver circuit test) lists) ι Q ∧ Law Q ∧
      nominal Q Z = nominal p statistic ∧ Calibrated Q Z (coordinate G 0) ∧
      risk Q Z ≤ 10 * risk p statistic :=
  prescribed_scalar (c := circuit) (z := test) (A := A) (input 0) (output 0) (fun x => (device_spec (x 0) 0 1).1)
    allowed derivative works calibration

theorem vector_response :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → E → ℝ) (Z : Fin 1 → ι → ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ),
      Randomized (preset (Receiver circuit test) lists) 1 ι Q ∧ Law Q ∧
      Precision.Joint Q Z m G W ∧
      W ≤ (10*((1:ℕ):ℝ)) • covariance :=
  prescribed_vector (c := circuit) (z := test) (A := A) (input 0) (output 0) (fun x => (device_spec (x 0) 0 1).1)
    allowed derivative works joint rank_one (by decide)

#print axioms allowed
#print axioms actual
#print axioms derivative
#print axioms works
#print axioms law_near
#print axioms expect
#print axioms calibration
#print axioms mean_value
#print axioms covariance_value
#print axioms joint
#print axioms rank_one
#print axioms scalar_response
#print axioms vector_response

end QuantumLearning.PaperWitness.Nuisance
