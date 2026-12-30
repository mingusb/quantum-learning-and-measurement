import FisherSaddle
import FisherConstant

/-!
# Single-copy supporting testers and the concave envelope
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {r m q : ℝ} {A : Mat n × Mat n}

/-- The same two witnesses maximize every nonnegative combination at this gauge. -/
def Supports (V : Submodule ℝ (Mat n)) (U W : Matrix n k ℂ) (A : Mat n × Mat n) : Prop :=
  tester V A.1 ∧ A.2 ∈ signedSet V ∧
  (∀ F, tester V F → amp F W ≤ amp A.1 W) ∧
  (∀ S ∈ signedSet V, tag U W S ≤ tag U W A.2)

omit [DecidableEq k] in
theorem supports_exists [Nonempty n] (hv : traceless V) (U W : Matrix n k ℂ) :
    ∃ A, Supports V U W A := by
  have hf := uniform_tester hv
  have hc : Continuous (fun F => amp F W) := by
    unfold amp ampSq rp
    fun_prop
  obtain ⟨F,hF,h1⟩ := (testers_compact V).exists_isMaxOn ⟨_,hf⟩ hc.continuousOn
  obtain ⟨S,hS,h2⟩ := (signedSet_compact V).exists_isMaxOn ⟨_,(signedSet_both hf).1⟩
    (tag_continuous U W).continuousOn
  exact ⟨(F,S), hF,hS,fun _ h => h1 h,fun _ h => h2 h⟩

omit [DecidableEq k] in
theorem Supports.abs (ha : Supports V U W A) (hf : tester V F) :
    |tag U W F| ≤ tag U W A.2 := by
  have hb := signedSet_both hf
  have hl := ha.2.2.2 _ hb.2
  rw [show tag U W (-F) = - tag U W F by simp [tag]] at hl
  exact abs_le.mpr ⟨neg_le.mp hl,ha.2.2.2 _ hb.1⟩

omit [DecidableEq k] in
theorem Supports.nonneg (ha : Supports V U W A) : 0 ≤ tag U W A.2 :=
  (abs_nonneg _).trans (ha.abs ha.1)

theorem cq_concave : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) cq := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb he
  have square {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) :
      (Real.sqrt (2*(1-z^2)))^2 = 2*(1-z^2) := by
    apply Real.sq_sqrt
    nlinarith [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have hxy : a*x+b*y ∈ Set.Icc (0:ℝ) 1 := convex_Icc 0 1 hx hy ha hb he
  have hl : a*Real.sqrt (2*(1-x^2)) + b*Real.sqrt (2*(1-y^2)) ≤
      Real.sqrt (2*(1-(a*x+b*y)^2)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    apply (mixture_square ha hb he _ _).trans
    rw [square hx,square hy,square hxy]
    linarith only [mixture_square ha hb he x y,he]
  simp only [smul_eq_mul,cq]
  linarith only [hl,he]

def gain (m r q a b : ℝ) := 2*(q*Real.sqrt m*a+cq q*m*(b+r))

theorem gain_concave (hm : 0 ≤ m) (hr : 0 ≤ r) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fun q => gain m r q a b) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy p s hp hs he
  have h := cq_concave.2 hx hy hp hs he
  simp only [gain,smul_eq_mul] at h ⊢
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hm (add_nonneg hb hr))]

theorem gain_mono (hm : 0 ≤ m) (hq : 0 ≤ q) (r : ℝ) {x y s t : ℝ}
    (hx : x ≤ s) (hy : y ≤ t) : gain m r q x y ≤ gain m r q s t := by
  have hc : 0 ≤ cq q := le_trans zero_le_one (cq_ge q)
  unfold gain
  gcongr

end Phase.Metrology

#print axioms Phase.Metrology.supports_exists
#print axioms Phase.Metrology.cq_concave
#print axioms Phase.Metrology.gain_concave

