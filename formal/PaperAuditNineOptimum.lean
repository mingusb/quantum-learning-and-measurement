import PaperAuditNineRecover
import WordArmsOptimum

/-!
# One optimal amplitude derivative realizes all seven prices
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Phase _root_.Phase.Metrology Matrix WordArms WordContour
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
  {S : Submodule ℝ (Mat n)} {H D X X' : Mat n} {V W : Matrix n k ℂ}
  {r K d s l : ℝ}

theorem optimal_price [Nonempty n] (hv : traceless S) (hx : proc S (V*Vᴴ))
    (hr : 0 < r) (hs : 0 ≤ s) (hw : ∀ F, tester S F → ampSq F W ≤ s^2) :
    ∃ (g : Mat k) (K d : ℝ), g.IsHermitian ∧ 0 ≤ K ∧ 0 ≤ d ∧
      (∀ F, tester S F → charge V (twist V W g) r F ≤ K) ∧
      (∀ h : Mat k, h.IsHermitian → ∃ F, tester S F ∧ K ≤ charge V (twist V W h) r F) ∧
      ∀ l, 0 < l → l < 1 → Measured S (V*Vᴴ) (W*Vᴴ+V*Wᴴ) r s K d l := by
  obtain ⟨g,f,H,D,w,K,d,hg,hf,h,hm,hK,hd,hu,hb,_,hh,hq,ht⟩ := joint_optimum hv hr V W
  refine ⟨g,K,d,hg,hK,hd,hu,?_,?_⟩
  · intro a ha
    obtain ⟨F,hF,hmax⟩ := worst_tester hv V (twist V W a) r
    exact ⟨F,hF,(hb _ ha).trans (joint_le hr.le hm hmax)⟩
  · intro l hl hl'
    have hb' : DualBound V H D d := fun a ha => ht.2 ⟨a,ha,rfl⟩
    have hs' := (horizontal_min h.total.1 hf hh).trans (hw _ h.total)
    have h' := produce hx h hh hr.le hs hs' hq hb' hl hl'
    rwa [twist_tangent V W hf] at h'

/-- Choose the orientation of the cross block with nonnegative slope. -/
theorem face (hx : X.IsHermitian) (hx' : X'.IsHermitian)
    (h : Measured S X X' r s K d l) :
    ∃ (Z : Mat n) (y : ℝ), cross S Z ∧ (X*Z).trace = ((1-y : ℝ) : ℂ) ∧
      0 ≤ y ∧ y ≤ loss l*d^2 ∧ 0 ≤ (X'*Z).trace.im ∧
      rate r s l d y K (X'*Z).trace.im := by
  obtain ⟨Z,y,hZ,he,h0,h1,h2⟩ := h
  rcases le_total 0 (X'*Z).trace.im with hp|hp
  · rw [abs_of_nonneg hp] at h2
    exact ⟨Z,y,hZ,he,h0,h1,hp,h2⟩
  · obtain ⟨F,G,hf,hg,hb⟩ := hZ
    rw [abs_of_nonpos hp] at h2
    refine ⟨Zᴴ,y,⟨G,F,hg,hf,block_flip hb⟩,?_,h0,h1,?_,?_⟩
    · rw [trace_adj hx, he, Complex.conj_ofReal]
    · rw [trace_adj hx', Complex.conj_im]
      exact neg_nonneg.mpr hp
    · rwa [trace_adj hx', Complex.conj_im]

/-- One-copy score to a common velocity, a common defect, and actual
tester cross blocks for every alignment parameter. No inverse of the
process, tester, or nominal Gram matrix is assumed. -/
theorem price_phase [Nonempty n] (hv : traceless S) (hx : proc S X) (hV : X = V*Vᴴ)
    (had : ∃ W : Matrix n k ℂ, X' = W*Vᴴ+V*Wᴴ) (hr : 0 < r) :
    ∃ (U : Matrix n k ℂ) (K d : ℝ), X' = U*Vᴴ+V*Uᴴ ∧ 0 ≤ K ∧ 0 ≤ d ∧
      (∀ F, tester S F → charge V U r F ≤ K) ∧
      ∀ l, 0 < l → l < 1 →
      ∃ (Z : Mat n) (y : ℝ), cross S Z ∧ (X*Z).trace = ((1-y : ℝ) : ℂ) ∧
        0 ≤ y ∧ y ≤ loss l*d^2 ∧ 0 ≤ (X'*Z).trace.im ∧
        rate r (Real.sqrt (jOne S X X')/2) l d y K (X'*Z).trace.im := by
  obtain ⟨W,s,hW,hs,hw,he⟩ := optimal_amplitude hv hV had
  have hx' : proc S (V*Vᴴ) := hV ▸ hx
  obtain ⟨g,K,d,hg,hK,hd,hu,_,ha⟩ := optimal_price hv hx' hr hs (W := W) hw
  have hU := hW.trans (twist_tangent V W hg).symm
  have hD : X'.IsHermitian := hW.symm ▸ gram_derivative_hermitian V W
  have hscale : Real.sqrt (jOne S X X')/2 = s := by
    rw [← he, show 4*s^2 = (2*s)^2 by ring, Real.sqrt_sq (by positivity)]
    ring
  refine ⟨_,K,d,hU,hK,hd,hu,fun l hl hl' => ?_⟩
  rw [hscale]
  apply face hx.1.isHermitian hD
  rw [hW,hV]
  exact ha l hl hl'

#print axioms optimal_price
#print axioms face
#print axioms price_phase
end QuantumLearning.Nine
