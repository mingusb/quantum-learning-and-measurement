import StopBridgeScalarMean
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

structure Disk (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball 0 1)
  continuous : ContinuousOn f (closedBall 0 1)
  smooth : DifferentiableAt ℂ f 1
  anchor : f 1 = 1

open scoped Classical in
def shrink (f : ℂ → ℂ) (s : ℝ) := if band s then fun z : ℂ => f (s*z) else fun _ => f 0

theorem enter (hs : band s) (hz : z ∈ closedBall (0:ℂ) 1) :
    (s:ℂ)*z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
  rw [mem_closedBall,dist_zero_right] at hz
  exact (mul_le_of_le_one_right hs.1.le hz).trans_lt hs.2

theorem Disk.shrunk (hf : Disk f) (s : ℝ) : inside (shrink f s) := by
  intro z hz
  rw [shrink]
  split
  next hs => exact (hf.analytic _ (enter hs hz)).comp (analyticAt_const.mul analyticAt_id)
  exact analyticAt_const

theorem Disk.pointwise (hf : Disk f) (hz : z ∈ closedBall (0:ℂ) 1) :
    Tendsto (fun s => shrink f s z) (𝓝[<] 1) (𝓝 (f z)) := by
  have h : Tendsto (fun s : ℝ => (s:ℂ)*z) (𝓝[<] 1) (𝓝[closedBall (0:ℂ) 1] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [one_mul] using radial_tendsto.mul_const z,?_⟩
    exact band_eventual.mono fun _ hs => ball_subset_closedBall (enter hs hz)
  refine ((hf.continuous _ hz).tendsto.comp h).congr' ?_
  filter_upwards [band_eventual] with s hs
  rw [shrink,ite_eq_left hs];rfl

theorem Disk.loss_continuous (hf : Disk f) : Continuous (loss f) :=
  continuous_entropy.comp (boundary_continuous hf.continuous)

theorem Disk.loss_limit (hf : Disk f) (t : ℝ) :
    Tendsto (fun s => loss (shrink f s) t) (𝓝[<] 1) (𝓝 (loss f t)) :=
  (continuous_entropy.tendsto _).comp (hf.pointwise (sphere_subset_closedBall (circle_sphere t)))

theorem Disk.offset_limit (hf : Disk f) (hr : band r) (hn : f r ≠ 0) :
    Tendsto (fun s => correction (shrink f s) r) (𝓝[<] 1) (𝓝 (correction f r)) := by
  have hh := hf.pointwise (ball_subset_closedBall hr.ball)
  have hc : ContinuousAt offset (f r) := by
    unfold offset
    fun_prop (disch:=exact norm_ne_zero_iff.mpr hn)
  exact ((hc.tendsto.comp hh).const_mul 2).div_const _

#print axioms Disk.shrunk
#print axioms Disk.pointwise
#print axioms Disk.loss_limit
#print axioms Disk.offset_limit
end Local
end Phase.Certification.Integrated
