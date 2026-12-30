import ResetBridgeFiniteAngle

/-!
# Upper Taylor enclosures for the two interrogation lengths
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

def hiK : ℝ := 0.999999995000000005
def hiK2 : ℝ := 0.999999980000000068
def hiS : ℝ := 0.999999998333333335
def hiS2 : ℝ := 1.999999986666666700
def hiD : ℝ := 0.499999999583333335
def loE : ℝ := 0.000000004999999995

lemma sine_upper {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) :
    Real.sin x ≤ x - x^3/6 + x^5/100 := by
  have hr := (abs_le.mp (Real.sin_bound (x:=x) (by rwa [abs_of_nonneg h]))).2
  rw [abs_of_nonneg h] at hr
  linarith only [hr]

lemma half_square : deficit probe = 2*Real.sin 0.00005^2 := by
  change 1 - Real.cos 0.0001 = _
  rw [show (0.0001:ℝ)=2*0.00005 by norm_num,Real.cos_two_mul']
  linarith only [Real.sin_sq_add_cos_sq 0.00005]

theorem deficit_second : loE ≤ deficit probe ∧ deficit probe / probe.θ^2 ≤ hiD := by
  have hl := (le_div_iff₀ (by norm_num [probe] : (0:ℝ)<probe.θ^2)).mp deficit_bounds.2.1
  refine ⟨(le_trans (by norm_num [loE,loD,probe]) hl), ?_⟩
  rw [div_le_iff₀ (by norm_num [probe] : 0 < probe.θ^2),half_square]
  have hs := sine_upper (show 0 ≤ (0.00005:ℝ) by norm_num) (by norm_num)
  have hp : 0 ≤ Real.sin 0.00005 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith only [Real.pi_gt_three])).le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hs 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [probe,hiD])

theorem cosine_upper : probe.k ≤ hiK ∧ probe.ks 2 ≤ hiK2 := by
  constructor
  · have h := deficit_second.1
    unfold deficit at h
    linarith only [h, show hiK+loE=1 by norm_num [hiK,loE]]
  rw [two,show (0.0002:ℝ)=2*0.0001 by norm_num,Real.cos_two_mul']
  have h := Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.0001)
  unfold hiK2
  linarith only [Real.sin_sq_add_cos_sq 0.0001,pow_le_pow_left₀ (by norm_num) h 2]

theorem sine_upper_bounds : probe.s / probe.θ ≤ hiS ∧
    (1-(probe.ks 2)^2)/probe.θ^2 ≤ hiS2^2 := by
  have hh : 0 < probe.θ := by norm_num [probe]
  constructor
  · rw [div_le_iff₀ hh]
    exact (sine_upper (x:=0.0001) (by norm_num) (by norm_num)).trans (by norm_num [probe,hiS])
  have ht : 1 - (probe.ks 2)^2 = Real.sin 0.0002 ^ 2 := by
    rw [two]
    linarith only [Real.sin_sq_add_cos_sq 0.0002]
  rw [ht, ← div_pow]
  have hp : 0 ≤ Real.sin 0.0002 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith only [Real.pi_gt_three])).le
  apply pow_le_pow_left₀ (div_nonneg hp hh.le)
  rw [div_le_iff₀ hh]
  exact (sine_upper (x:=0.0002) (by norm_num) (by norm_num)).trans (by norm_num [probe,hiS2])

end QuantumLearning.GatePair.Three.FiniteTest

#print axioms QuantumLearning.GatePair.Three.FiniteTest.sine_upper
#print axioms QuantumLearning.GatePair.Three.FiniteTest.half_square
#print axioms QuantumLearning.GatePair.Three.FiniteTest.deficit_second
#print axioms QuantumLearning.GatePair.Three.FiniteTest.cosine_upper
#print axioms QuantumLearning.GatePair.Three.FiniteTest.sine_upper_bounds

