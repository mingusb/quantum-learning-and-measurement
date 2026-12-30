import FisherWeights
import FisherRecession

/-!
# Feasible normalized arms with a common component
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {p t δ b s : ℝ}

def branch (H F : Mat n) (p : ℝ) : Mat n :=
  (6/5*p) • F + reserve p • H

theorem branch_tester (hf : tester V F) (hh : tester V H)
    (hp : 0 ≤ p) (ha : 0 ≤ reserve p) : tester V (branch H F p) :=
  tester.mix hf hh (by positivity) ha (by unfold reserve; ring)

omit [Fintype k] [DecidableEq n] [DecidableEq k] in
theorem privateState_pos (hf : F.PosSemidef) (U : Matrix n k ℂ) :
    (privateState U F).PosSemidef := hf.conjTranspose_mul_mul_same U

omit [Fintype k] [DecidableEq n] [DecidableEq k] in
theorem branch_psd (hf : F.PosSemidef) (hp : 0 ≤ p) (U : Matrix n k ℂ) (H : Mat n) :
    (privateState U (branch H F p) - reserve p • privateState U H).PosSemidef := by
  rw [branch,privateState_add,add_sub_cancel_right]
  exact (privateState_pos hf U).smul (by positivity)

omit [Fintype k] [DecidableEq n] [DecidableEq k] in
theorem branch_difference (U : Matrix n k ℂ) (F G H : Mat n) (p t : ℝ) :
    privateState U (branch H F p) - privateState U (branch H G t) =
    (6/5:ℝ) • (privateState U (p • F-t • G) - (p-t) • privateState U H) := by
  rw [branch,branch,privateState_add,privateState_add,privateState_sub,reserve,reserve]
  module

omit [DecidableEq k] in
theorem signed_trace (hx : proc V (U*Uᴴ)) (hf : tester V F) (hg : tester V G) (p t : ℝ) :
    (privateState U (p • F-t • G)).trace.re = p-t := by
  rw [privateState_sub,trace_sub,trace_smul,trace_smul,privateState_trace hx hf,
    privateState_trace hx hg]
  simp

omit [DecidableEq n] [DecidableEq k] in
theorem branch_tag (U W : Matrix n k ℂ) (F G H : Mat n) (p t : ℝ) :
    tag U W (branch H F p) - tag U W (branch H G t) =
      6/5 * (tag U W (p • F - t • G) - (p-t)*tag U W H) := by
  rw [branch,branch,tag_sadd,tag_sadd,tag_ssub,reserve,reserve]
  ring

theorem branch_phase (hx : proc V (U*Uᴴ)) (hf : tester V F) (hg : tester V G)
    (hh : tester V H) (hs : 0 ≤ s) (hs' : ampSq H W ≤ s^2) (hd : 0 ≤ δ)
    (hb : ∀ h : Mat k, h.IsHermitian → b ≤ fit U W δ (H,p • F-t • G) h) :
    b ≤ δ*s + (5/6)*(tag U W (branch H F p)-tag U W (branch H G t)) := by
  have h1 : (tag U W H • (1 : Mat k)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)
  have h2 := hb _ h1
  have h3 : amp H (twist U W (tag U W H • 1)) ≤ s := by
    apply le_of_sq_le_sq _ hs
    rw [amp_sq hh.1,twist_center hx hh]
    nlinarith [sq_nonneg (tag U W H)]
  rw [fit,twist_tag U W h1,rp_smul,rp_one,signed_trace hx hf hg] at h2
  rw [branch_tag]
  linarith only [h2,mul_le_mul_of_nonneg_left h3 hd]

end Phase.Metrology

#print axioms Phase.Metrology.branch_phase
#print axioms Phase.Metrology.branch_difference

