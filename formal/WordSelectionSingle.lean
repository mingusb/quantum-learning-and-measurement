import WordSelectionCalls
import WordFamilyTen
import PhaseParityTangent

/-!
# The largest quadrature slope is bounded by one-copy information
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}

theorem slope_bound (hx : proc S X) (hV : X = V*Vᴴ) (hD : D = W*Vᴴ+V*Wᴴ)
    (hz : cross S Z) (he : (X*Z).trace.im = 0) :
    (D*Z).trace.im^2 ≤ jOne S X D := by
  obtain ⟨F,G,hf,hg,hp⟩ := hz
  let u := -Complex.I
  have hu : u * conj u = 1 := by simp [u]
  let H : Bool → Mat n := fun b => if b then quadrature F Z G u else quadrature F Z G (-u)
  have hpos : ∀ b, (H b).PosSemidef := by
    rintro (_|_)
    · exact quadrature_psd hp (by simpa using hu : -u * conj (-u) = 1)
    exact quadrature_psd hp hu
  have ht : tester S (∑ i, H i) := by
    rw [Fintype.sum_bool]
    simp only [H, ite_true, Bool.false_eq_true, ite_false, quadrature_sum, smul_add]
    exact hf.mix hg (by norm_num) (by norm_num) (by norm_num)
  apply le_trans _ (oneFisher_le_jOne hV hD hpos ht)
  have hd : D.IsHermitian := by rw [hD]; exact gram_derivative_hermitian _ _
  have hg₀ : rp (H true) D - rp (H false) D = (D*Z).trace.im := by
    simpa [H,u,Complex.mul_re] using quadrature_difference hd F Z G u
  have p : rp (H true) X = 1/2 := by
    simpa [H,u,Complex.mul_re,he] using quadrature_rp (Z:=Z) (u:=u)
      (hf.rp_eq hx) (hg.rp_eq hx) hx.1.isHermitian
  have q : rp (H false) X = 1/2 := by
    simpa [H,u,Complex.mul_re,he] using quadrature_rp (Z:=Z) (u:=-u)
      (hf.rp_eq hx) (hg.rp_eq hx) hx.1.isHermitian
  rw [oneFisher, Fintype.sum_bool, p, q, ← hg₀]
  nlinarith [sq_nonneg (rp (H true) D + rp (H false) D)]

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.slope_bound

