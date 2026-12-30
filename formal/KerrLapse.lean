import KerrDescent

/-!
# Positive proper-time and Mino rates for every continuous latitude profile
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000


def weight (a R : ℝ) (z : ℝ → ℝ) (x : ℝ) := (R-x)^2 + a^2*(z x)^2

def minoRate (a R e l q x : ℝ) := 1 / Real.sqrt (pot a R e l q x)

def lapse (a R e l q : ℝ) (z : ℝ → ℝ) (x : ℝ) :=
  weight a R z x * minoRate a R e l q x

variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

theorem mino_ok (d : Interval a R e l q s) : Regular s (minoRate a R e l q) := by
  refine ⟨d.toDomain,?_,fun x hx => one_div_pos.mpr (Real.sqrt_pos.mpr (d.potential x hx))⟩
  have c : Continuous (pot a R e l q) := by unfold pot radial; fun_prop
  exact continuousOn_const.div (c.sqrt.continuousOn) (fun x hx =>
    (Real.sqrt_pos.mpr (d.potential x hx)).ne')

theorem weight_pos (d : Interval a R e l q s) (z : ℝ → ℝ) (hx : x ∈ s) :
    0 < weight a R z x := by
  have h := d.positive x hx
  unfold weight
  positivity

theorem lapse_ok (d : Interval a R e l q s) (cz : ContinuousOn z s) :
    Regular s (lapse a R e l q z) := by
  have cu : ContinuousOn (weight a R z) s :=
    ((continuousOn_const.sub continuousOn_id).pow 2).add (continuousOn_const.mul (cz.pow 2))
  exact ⟨d.toDomain,cu.mul (mino_ok d).cont,
    fun x hx => mul_pos (weight_pos d z hx) ((mino_ok d).pos x hx)⟩

theorem speed_identity (d : Interval a R e l q s) (z : ℝ → ℝ) (hx : x ∈ s) :
    weight a R z x ^ 2 * (-(lapse a R e l q z x)⁻¹) ^ 2 = pot a R e l q x := by
  have e := Real.sq_sqrt (d.potential x hx).le
  have n := (weight_pos d z hx).ne'
  unfold lapse minoRate
  rw [mul_inv, one_div, inv_inv, neg_sq, mul_pow,e]
  field_simp

end QuantumLearning.Tidal.Flow.Infall

#print axioms QuantumLearning.Tidal.Flow.Infall.mino_ok
#print axioms QuantumLearning.Tidal.Flow.Infall.weight_pos
#print axioms QuantumLearning.Tidal.Flow.Infall.lapse_ok
#print axioms QuantumLearning.Tidal.Flow.Infall.speed_identity

