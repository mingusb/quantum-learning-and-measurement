import StopBridgeSmooth

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U V : Mat D} {K : Matrix (B × ι) (Slots m D × A) ℂ}
  {S : Simulator D A B} {δ : ℝ}

lemma cost_scale (m n : ℕ) {r δ : ℝ} (h : 0 ≤ r) (hr : r ≤ δ) :
    min 1 (n * localCost m r) ≤ 3/2 * channelScale m n δ := by
  rw [channelScale,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/2)]
  refine le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans ?_)
  have hsq : ((m:ℝ) * r)^2 ≤ ((m:ℝ)*δ)^2 := by gcongr
  rw [localCost,mul_left_comm]
  gcongr

omit [DecidableEq ι] in
theorem Approximates.parallel (h : Approximates m U S (output K))
    (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hb : ‖V - U‖ ≤ δ) (n : ℕ) :
    distance (many n (S.install m U V)) (many n (output K V)) ≤
      3/2 * channelScale m n δ :=
  ((h V hv).parallel_bound (S.install_valid _ hu hv) (output_valid hm ht hv)
    (localCost_nonneg _ _) n).trans (cost_scale m n (norm_nonneg _) hb)

omit [DecidableEq ι] in
theorem Approximates.adaptive (h : Approximates m U S (output K))
    (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hb : ‖V - U‖ ≤ δ) {F G : Mat κ → Mat η}
    (hw : Network (S.install m U V) (output K V) n F G) (X : Mat κ) :
    traceNorm (F X - G X) / 2 ≤ (3/2 * channelScale m n δ) * traceNorm X :=
  (hw.bound (S.install_valid _ hu hv) (output_valid hm ht hv) (localCost_nonneg _ _)
    (h V hv) X).trans (mul_le_mul_of_nonneg_right
      (cost_scale m n (norm_nonneg _) hb) (norm_nonneg' X))

theorem channel_upper [Nonempty B] [Nonempty ι] (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Matches U (S.install m U) (output K) ∧
      ∀ (n : ℕ) (δ : ℝ) (V : Mat D), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        distance (many n (S.install m U V)) (many n (output K V)) ≤
          3/2 * channelScale m n δ ∧
        ∀ (κ η : Type) [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
          (F G : Mat κ → Mat η), Network (S.install m U V) (output K V) n F G →
            ∀ X, traceNorm (F X - G X) / 2 ≤ (3/2 * channelScale m n δ) * traceNorm X := by
  obtain ⟨S,hs⟩ := channel_design hm ht hu
  refine ⟨S,hs.matches hu,fun n δ V hv hb =>
    ⟨hs.parallel hm ht hu hv hb n,?_⟩⟩
  intro κ η _ _ _ _ F G hw X
  exact hs.adaptive hm ht hu hv hb hw X

#print axioms Approximates.adaptive
#print axioms channel_upper
end Phase.Radius
