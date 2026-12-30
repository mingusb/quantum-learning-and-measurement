import ReceiverDecisionSingleField
import ReceiverDecisionFamilyMinimax
import ReceiverDecisionUniversal

/-!
S41, S42 and S44 on the stored waveform. Require exactly the two
optimal binary laws. For uncertain amplitude use the entire interval
from the stored signal up to twice its strength.
-/

noncomputable section
namespace QuantumLearning.PaperWitness.Waveform

open Set Receiver.Decision Receiver.Decision.Confined
open scoped Real
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

abbrev angle := separation earth offsetSpace
abbrev target : Pair Bool := (binary (-Real.sin angle), binary (Real.sin angle))
def requirement : Set (Pair Bool) := {target}

theorem probabilities :
    1/2 < odds earth offsetSpace ∧ odds earth offsetSpace < 1 ∧
    1/2 < signOdds earth offsetSpace ∧ signOdds earth offsetSpace < odds earth offsetSpace := by
  obtain ⟨a,b⟩ := fitted_excess
  obtain ⟨c,d⟩ := sign_constant_background
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d]

theorem target_laws : Valid target ∧ target.1 ≠ target.2 ∧
    Real.cos angle = affinity target.1 target.2 := by
  obtain ⟨l,h⟩ := angle_range earth offsetSpace
  obtain ⟨v,q⟩ := exact_pair l h
  refine ⟨v,?_,q⟩
  intro he
  have hz := congrFun he true
  have ho := probabilities.1
  simp only [binary, ite_true, angle] at hz
  unfold odds at ho
  linarith only [ho,hz]

theorem criterion : Convex ℝ requirement ∧ IsClosed requirement ∧
    ∃ L : Phase (Tape Index), Rejects L offsetSpace ∧ L.eval earth = angle ∧
      ∃ M : Readout Bool, meets (coherent L M) earth offsetSpace requirement := by
  have hc : Convex ℝ requirement := convex_singleton _
  have hg : IsClosed requirement := isClosed_singleton
  obtain ⟨L,hn,he,h⟩ := one_qubit.{0} earth offsetSpace
  refine ⟨hc,hg,L,hn,he,(h Bool requirement hc hg).mp ?_⟩
  exact (alternatives L hn he hc hg).1.mpr
    ⟨target,rfl,target_laws.1,target_laws.2.2.le⟩

theorem actual : possible.{0,0} earth offsetSpace requirement ∧
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      (∀ x ∈ offsetSpace, phase_sum u x = 0) ∧ phase_sum u earth = angle ∧
      ∀ z : ℂ, ((tide_reading hu M).law (baseline z),
        (tide_reading hu M).law (baseline z + programme stored)) = target := by
  obtain ⟨u,hu,hn,he,h⟩ := tidal_experiment.{0} earth offsetSpace
  obtain ⟨a,b⟩ := h Bool requirement criterion.1 criterion.2.1
  have hp := b.mpr ⟨target,rfl,target_laws.1,target_laws.2.2.le⟩
  obtain ⟨M,hm⟩ := a.mp hp
  refine ⟨hp,u,hu,M,hn,he,fun z => ?_⟩
  rw [csv_to_receiver]
  exact hm _ (baseline_mem z)

theorem optimum :
    (∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ offsetSpace, odds earth offsetSpace ≤ average_success (tide_reading hu M) earth x) ∧
    (∃ R, apparatus.{0} R ∧ ∀ x ∈ offsetSpace,
      signOdds earth offsetSpace ≤ random_sign R earth x) ∧
    (∃ R, apparatus.{0} R ∧ ∀ x ∈ offsetSpace,
      signOdds earth offsetSpace ≤ either_sign R earth x) ∧
    (∃ R, Kept R ∧ ∀ x ∈ offsetSpace, signOdds earth offsetSpace ≤ either_sign R earth x) := by
  obtain ⟨a,b⟩ := both_signs earth offsetSpace (signOdds earth offsetSpace)
  exact ⟨(probability earth offsetSpace _).mpr le_rfl,a.mpr le_rfl,b.mpr le_rfl,
    (hidden_sign earth offsetSpace _).2.mpr le_rfl⟩

def scale : ℝ →ₗ[ℝ] Tape Index where
  toFun a := a • earth
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

def signals := scale '' Icc (1:ℝ) 2

theorem range_convex : Convex ℝ signals := (convex_Icc _ _).linear_image scale

theorem endpoints : earth ∈ signals ∧ scale 2 ∈ signals ∧ earth ≠ scale 2 := by
  refine ⟨⟨1,by norm_num,one_smul ℝ _⟩,⟨2,by norm_num,rfl⟩,?_⟩
  intro he
  have hz := congrArg (fun e => ‖offsetSpace.mkQ e‖) he
  change ‖offsetSpace.mkQ earth‖ = ‖offsetSpace.mkQ ((2:ℝ) • earth)‖ at hz
  rw [map_smul,norm_smul,quotient_distance,Real.norm_eq_abs,abs_of_pos (by norm_num)] at hz
  linarith only [hz,earth_fitted.1]

theorem range_distance : Family.Small signals offsetSpace ∧
    Family.least signals offsetSpace = angle := by
  have h : ∀ e ∈ signals, Metric.infDist e (offsetSpace : Set _) ∈ Icc angle (2*angle) := by
    rintro _ ⟨a,ha,rfl⟩
    change Metric.infDist (a • earth) (offsetSpace : Set _) ∈ _
    rw [← quotient_distance,map_smul,norm_smul,quotient_distance,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ha.1] : 0 ≤ a)]
    unfold angle
    rw [earth_angles.2]
    exact ⟨le_mul_of_one_le_left Metric.infDist_nonneg ha.1,
      mul_le_mul_of_nonneg_right ha.2 Metric.infDist_nonneg⟩
  constructor
  · intro e he
    refine (h e he).2.trans ?_
    unfold angle
    rw [earth_angles.2]
    linarith only [Real.pi_gt_three,earth_fitted.2]
  apply le_antisymm
  · exact (Family.lower offsetSpace endpoints.1).trans_eq earth_angles.2.symm
  exact Family.greatest ⟨earth,endpoints.1⟩ (fun e he => (h e he).1)

theorem robust :
    (∃ R, apparatus.{0} R ∧ ∀ e ∈ signals, ∀ x ∈ offsetSpace,
      odds earth offsetSpace ≤ average_success R e x) ∧
    (∃ R, apparatus.{0} R ∧ ∀ e ∈ signals, ∀ x ∈ offsetSpace,
      signOdds earth offsetSpace ≤ random_sign R e x) ∧
    (∃ R, apparatus.{0} R ∧ ∀ e ∈ signals, ∀ x ∈ offsetSpace,
      signOdds earth offsetSpace ≤ either_sign R e x) := by
  have h := Family.minimax ⟨earth,endpoints.1⟩ range_convex range_distance.1
  have hp : odds earth offsetSpace = Family.value signals offsetSpace := by
    rw [Family.value,range_distance.2]; rfl
  have hq : signOdds earth offsetSpace = Family.hidden signals offsetSpace := by
    rw [Family.hidden,range_distance.2]; rfl
  exact ⟨(h _).1.mpr hp.le,(h _).2.1.mpr hq.le,(h _).2.2.mpr hq.le⟩

#print axioms probabilities
#print axioms target_laws
#print axioms criterion
#print axioms actual
#print axioms optimum
#print axioms range_convex
#print axioms endpoints
#print axioms range_distance
#print axioms robust

end QuantumLearning.PaperWitness.Waveform
