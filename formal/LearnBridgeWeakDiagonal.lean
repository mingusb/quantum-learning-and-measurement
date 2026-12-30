import LearnBridgeWeakTests

/-!
# One subsequence for a countable family of bounded coefficients on different domains
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace QuantumLearning.Calibration.Subsequence
open scoped Classical
variable {I : Type} {Y : I → Type} [∀ i, MeasurableSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : ℝ}

open TopologicalSpace

def Stable (μ : Measure Ω) (u : ℕ → Ω → ℂ) :=
  ∀ f : Ω → ℂ, Integrable f μ → CauchySeq (fun n => ∫ x, u n x * f x ∂μ)

theorem diagonal [Countable I] (ν : ∀ i, Measure (Y i))
    [∀ i, SecondCountableTopology (Lp ℂ 1 (ν i))]
    (u : ∀ i, ℕ → Y i → ℂ) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hu : ∀ i n, Measurable (u i n)) (hb : ∀ i n x, ‖u i n x‖ ≤ c i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Stable (ν i) (fun n => u i (φ n)) := by
  let D (i : I) := TopologicalSpace.denseSeq (Lp ℂ 1 (ν i))
  let U (n : ℕ) (k : I × ℕ) := test (ν k.1) (u k.1 n) (D k.1 k.2)
  let S (k : I × ℕ) := Metric.closedBall (0:ℂ) (c k.1 * ‖D k.1 k.2‖)
  have hs (k) : IsCompact (S k) := isCompact_closedBall _ _
  have he (n : ℕ) : ∀ k, U n k ∈ S k := by
    intro k
    simpa only [S,U,Metric.mem_closedBall,dist_zero_right] using
      bound (hb k.1 n) (D k.1 k.2)
  obtain ⟨L,_,φ,hφ,hL⟩ := (isCompact_pi_infinite hs).tendsto_subseq (x := U) he
  refine ⟨φ,hφ,fun i f hf => ?_⟩
  have h (k : ℕ) : CauchySeq (fun n => test (ν i) (u i (φ n)) (D i k)) :=
    (tendsto_pi_nhds.mp hL (i,k)).cauchySeq
  have eq (n : ℕ) : (∫ x, u i (φ n) x * f x ∂ν i) =
      test (ν i) (u i (φ n)) (hf.toL1 f) := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toL1] with x hx
    rw [hx]
  simp_rw [eq]
  exact complete (hc i) (fun n => hu i (φ n)) (fun n => hb i (φ n))
    _ (TopologicalSpace.denseRange_denseSeq _) h

#print axioms diagonal

end QuantumLearning.Calibration.Subsequence
