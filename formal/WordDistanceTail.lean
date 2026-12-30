import WordDistancePath
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite length despite endpoint singularities
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000


def Speed (f d : ℝ → ℝ) (B : ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt f (d t) t ∧ scale t * (d t)^2 ≤ B^2

variable {f d : ℝ → ℝ} {B : ℝ}

theorem Speed.flip (h : Speed f d B) : Speed (fun t => -f (1-t)) (fun t => d (1-t)) B := by
  have hg : MapsTo (fun t => 1-t) (Icc (0:ℝ) 1) (Icc 0 1) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨(h.1.comp (continuous_const.sub continuous_id).continuousOn hg).neg,?_⟩
  intro t ht
  have ht' : 1-t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  obtain ⟨hd,he⟩ := h.2 (1-t) ht'
  constructor
  · simpa only [Function.comp_def,mul_neg,mul_one,neg_neg] using!
      (hd.comp t ((hasDerivAt_id' t).const_sub 1)).neg
  · rwa [show scale t = scale (1-t) by simp only [scale,sub_sub_cancel,min_comm]]

theorem Speed.start (h : Speed f d B) (hb : 0 ≤ B) : f (1/14) - f 0 ≤ B / 7 := by
  let g := fun x : ℝ => x^2 / 14
  have hm : MapsTo g (Icc 0 1) (Icc 0 1) := by
    intro x hx
    unfold g
    constructor
    · positivity
    · nlinarith [hx.1,hx.2]
  have he : ContinuousOn (f ∘ g) (Icc 0 1) :=
    h.1.comp (show Continuous g by unfold g; fun_prop).continuousOn hm
  have ht (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : g x ∈ Ioo (0:ℝ) 1 := by
    unfold g
    constructor <;> nlinarith [hx.1,hx.2]
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (f ∘ g) (d (g x)*(x/7)) x := by
    refine (h.2 _ (ht x hx)).1.comp x ?_
    convert ((hasDerivAt_id' x).pow 2).div_const 14 using 1
    norm_num
    ring
  obtain ⟨x,hx,hv⟩ := exists_hasDerivAt_eq_slope (f ∘ g)
    (fun x => d (g x)*(x/7)) zero_lt_one he hd
  have hh := (h.2 _ (ht x hx)).2
  have hx' : scale (g x) = x^2 := by
    have hh' : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    unfold scale g
    rw [min_eq_left (show 14*(x^2/14) ≤ 14*(1-x^2/14) by linarith only [hh']),min_eq_right (by linarith only [hh'])]
    ring
  rw [hx'] at hh
  have hq : d (g x)*x ≤ B := le_of_sq_le_sq (by rw [mul_pow,mul_comm]; exact hh) hb
  norm_num [g,Function.comp_def] at hv
  unfold g at hq
  linarith only [hv,hq]

end QuantumLearning.WordDistance

#print axioms QuantumLearning.WordDistance.Speed.flip
#print axioms QuantumLearning.WordDistance.Speed.start

