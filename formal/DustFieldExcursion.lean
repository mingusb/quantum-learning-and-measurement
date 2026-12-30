import DustFieldSample

/-!
# First-order displacement from the interpolated samples
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field.Samples

open Set Filter Topology
open scoped ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory

def interpolate (ps : List Panel) (t : ℝ) :=
  ((1:ℝ)/10^70) • wave ps (t/tick)

def travel (ps : List Panel) := (1.5/10^6:ℝ) * ‖shear (interpolate ps) finish‖

lemma interpolated_shear {ps : List Panel} (hj : Joined ps) (hn : ps.length = 200) :
    shear (interpolate ps) finish =
      (tick^2/(12*10^70)) • pair (weighted ps) := by
  unfold interpolate
  rw [seconds_integral]
  have he : (∫ t in (0:ℝ)..200, (200-t) • wave ps t) = moment ps := by
    rw [moment,hn,Nat.cast_ofNat]
  rw [he,exact_moment hj,smul_smul]
  congr 1
  ring

lemma travel_square {ps : List Panel} (hj : Joined ps) (hn : ps.length = 200)
    {p : Point} (hp : weighted ps = p) :
    travel ps ^ 2 = ((1.5/10^6:ℝ) * (tick^2/(12*10^70)))^2 *
      ((p.x:ℝ)^2 + (p.y:ℝ)^2) := by
  rw [travel,interpolated_shear hj hn,hp,norm_smul,Real.norm_eq_abs,mul_pow,
    mul_pow,sq_abs,pair_squared,mul_pow,mul_assoc]

theorem travel_bounds {ps : List Panel} (hj : Joined ps) (hn : ps.length = 200)
    {p : Point} (hp : weighted ps = p) (l u : ℝ) (hu : 0 < u)
    (hl : l^2 < ((1.5/10^6:ℝ) * (tick^2/(12*10^70)))^2 * ((p.x:ℝ)^2 + (p.y:ℝ)^2))
    (hh : ((1.5/10^6:ℝ) * (tick^2/(12*10^70)))^2 * ((p.x:ℝ)^2 + (p.y:ℝ)^2) < u^2) :
    l < travel ps ∧ travel ps < u := by
  rw [← travel_square hj hn hp] at hl hh
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (by unfold travel; positivity) hl,
    lt_of_pow_lt_pow_left₀ 2 hu.le hh⟩

end QuantumLearning.Receiver.Grain.Field.Samples

#print axioms QuantumLearning.Receiver.Grain.Field.Samples.interpolated_shear
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.travel_square
#print axioms QuantumLearning.Receiver.Grain.Field.Samples.travel_bounds

