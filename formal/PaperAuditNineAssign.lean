import PaperAuditNineSum
import PaperAuditNineOptimum
import WordArmsDilution

/-!
# One choice of velocities is sufficient for every sensor sequence
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Phase _root_.Phase.Metrology Matrix WordArms WordContour
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {ι Ω : Type} {n k : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : ∀ i, Submodule ℝ (Mat (n i))} {X D : ∀ i, Mat (n i)}
    {M : ℝ} {slots : Ω → Finset ι}

variable [∀ i, Nonempty (n i)] [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)]
    {V : ∀ i, Matrix (n i) (k i) ℂ}

/-- At each argument z the same assignment of deterministic processes
works for all words. The choices U, K, d do not depend on z either. -/
theorem assign_prices (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hV : ∀ i, X i = V i * (V i)ᴴ)
    (had : ∀ i, ∃ W : Matrix (n i) (k i) ℂ, D i = W * (V i)ᴴ + V i * Wᴴ)
    (h0 : ∀ i F, tester (S i) F → (D i * F).trace = 0)
    (hM : 0 < M) (hm : ∀ w, ScoreCap (slots w) S X D M) :
    ∃ (U : ∀ i, Matrix (n i) (k i) ℂ) (K d : ι → ℝ),
      (∀ i, D i = U i * (V i)ᴴ + V i * (U i)ᴴ) ∧
      (∀ i, 0 ≤ K i) ∧ (∀ i, 0 ≤ d i) ∧
      (∀ w l, 0 < l → l < 1 → pricedWord (slots w) M l K
        (fun i => Real.sqrt (jOne (S i) (X i) (D i))/2) d) ∧
      ∀ z : ℂ, ∃ Y : ∀ i, Mat (n i), ∀ i, proc (S i) (Y i) ∧
        ((1+angular (radius M) z*K i) • Y i -
          (V i + z • U i)*(V i + z • U i)ᴴ).PosSemidef := by
  choose U K d he hk hd hu hp using
    fun i => price_phase (hv i) (hx i) (hV i) (had i)
      (radius_pos hM)
  refine ⟨U,K,d,he,hk,hd,?_,?_⟩
  · intro w l hl hl'
    choose Z y hz ho hy hy' hb hc using fun i => hp i l hl hl'
    refine ⟨y,fun i => (D i * Z i).trace.im,fun i _ => ⟨hy i,hy' i⟩,
      fun i _ => hb i,fun i _ => hc i,?_⟩
    intro a ha ha' h
    let F := fun i => ((Fintype.card (n i) : ℝ)⁻¹) • (1 : Mat (n i))
    let T := fun i => a • Z i + (1-a) • F i
    have ht (i : ι) := dilute (hx i) (uniform_tester (hv i))
      (h0 i (F i) (uniform_tester (hv i))) (hz i) (ho i) ha.le ha'
    have hb' : ∑ i ∈ slots w, (D i * T i).trace.im =
        a * ∑ i ∈ slots w, (D i * Z i).trace.im := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (ht i).2.2
    rw [Finset.mul_sum, ← hb']
    exact hm w T (fun i => a*y i) (fun i _ => ⟨(ht i).1,(ht i).2.1⟩)
      (by rwa [← Finset.mul_sum])
  · intro z
    have hs (i : ι) : proc (S i) (V i * (V i)ᴴ) := (hV i) ▸ hx i
    have ht (i : ι) (F : Mat (n i)) (hf : tester (S i) F) :
        rp F (U i * (V i)ᴴ + V i * (U i)ᴴ) = 0 := by
      rw [← he i, rp_comm, rp, h0 i F hf, Complex.zero_re]
    exact Classical.axiomOfChoice fun i =>
      amplitude_majorant (hv i) (hs i) (ht i) (radius_pos hM) (hk i) (hu i) z

#print axioms assign_prices
end QuantumLearning.Nine
