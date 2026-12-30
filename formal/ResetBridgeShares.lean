import ResetBridgeBlend

/-!
# The archive weights and scores on the two sides of the second block
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


def firstX := (spin 23).cos
def beforeMarker := firstX*factor [4,5]
def rho := (high.t.x-beforeMarker*markerK)*(high.t.x-low.t.x).invPos
def mixed := rho*low.score+(1-rho)*high.score
def small : Q := ⟨1,4,by decide⟩
def large := 1-small
def leftOver := (spin 1).cos-large
def root := fine 4801766592990125
def live := fine 249585044854403213
def total := large*mixed+small*middle.score

lemma mixing :
    0 < low.t.x.val ∧ low.t.x.val < high.t.x.val ∧ high.t.x.val < markerK.val ∧
    0 < rho.val ∧ rho.val < 1 := by
  have h : ((0:Q).lt low.t.x && low.t.x.lt high.t.x && high.t.x.lt markerK &&
      (0:Q).lt rho && rho.lt 1) = true := by decide +kernel
  rwa [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Q.lt_iff,Q.lt_iff,Q.lt_iff,Q.lt_iff,Q.lt_iff,Q.zero,Q.one,and_assoc,and_assoc,
    and_assoc] at h

lemma mean_target :
    beforeMarker.val*markerK.val = rho.val*low.t.x.val+(1-rho.val)*high.t.x.val := by
  have h : (beforeMarker*markerK).eq (rho*low.t.x+(1-rho)*high.t.x) = true := by
    decide +kernel
  simpa only [Q.eq_iff,Q.mul_val,Q.add_val,Q.sub_val,Q.one] using h

theorem choice_score : Achieves (marker pulse rowL.tree rowH.tree) beforeMarker.val mixed.val := by
  obtain ⟨hl,hh,hk,hr,hr'⟩ := mixing
  rw [mixed,Q.add_val,Q.mul_val,Q.mul_val,Q.sub_val,Q.one]
  exact marker_mix low_score high_score ⟨hr.le,hr'.le⟩ ⟨hl.le,(hh.trans hk).le⟩
    ⟨(hl.trans hh).le,hk.le⟩ markerK_val ((hl.trans hh).trans hk) mean_target.le

theorem stop_score : Achieves onStop firstX.val mixed.val := by
  intro G hd hx
  refine choice_score.series [4,5] hd ?_
  rw [beforeMarker,Q.mul_val,factor_val (by simp)]
  linarith only [mul_le_mul_of_nonneg_left hx (Tree.product_range pulse [4,5]).1]

lemma live_estimates : 0 ≤ leftOver.val ∧ leftOver.val ≤ small.val ∧
    root.val^2 + leftOver.val^2 ≤ small.val^2 ∧ 0 ≤ live.val ∧
    leftOver.val*Real.cos ((4:ℕ)*pulse.θ) - root.val*Real.sin ((4:ℕ)*pulse.θ) ≤ live.val ∧
    goFactor.val*(firstX.val*live.val) ≤ small.val*middle.t.x.val := by
  have h : ((0:Q).le leftOver && leftOver.le small && (root.sq+leftOver.sq).le small.sq &&
      (0:Q).le live && (leftOver*(spin 4).cos-root*(spin 4).sin).le live &&
      (goFactor*(firstX*live)).le (small*middle.t.x)) = true := by decide +kernel
  simpa only [Bool.and_eq_true,Q.le_iff,Q.zero,Q.add_val,Q.sq_val,Q.mul_val,Q.sub_val,
    (spin_values 4).1,(spin_values 4).2,and_assoc] using h

theorem go_score (hm : G.mass = small.val) (hd : G.bias = 0)
    (hx : G.link ≤ firstX.val*live.val) :
    small.val*middle.score.val ≤ onGo.value true false G := by
  rw [← hm]
  refine middle_score.series [1,4,1,2] hd ?_
  refine (mul_le_mul_of_nonneg_left hx (Tree.product_range pulse [1,4,1,2]).1).trans ?_
  have h := live_estimates.2.2.2.2.2
  rwa [goFactor,factor_val (by simp),← hm] at h

lemma total_floor : 8729029378/10000000000 < total.val := by
  have h : (⟨8729029378,10000000000,by decide⟩ : Q).lt total = true := by decide +kernel
  rw [Q.lt_iff] at h
  convert h using 1
  norm_num [Q.val]

end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.stop_score
#print axioms QuantumLearning.GatePair.Gap.Check.go_score
#print axioms QuantumLearning.GatePair.Gap.Check.total_floor
