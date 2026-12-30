import ResetBridgeRecordDecision
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}

omit [Nonempty n] in
theorem Decision.endpoints (h : Decision V R N H) (hx : proc V X) (hz : proc V Z) :
    ∃ p : Eval n Chance, Strategy V R Chance N p ∧
      p X Subtype.val = H X ∧ p Z Subtype.val = H Z := by
  obtain ⟨p,hp,he⟩ := h.reduce (fun i : Bool => if i then X else Z)
    (by intro b;split <;> assumption)
  exact ⟨p,hp,he true,he false⟩

omit [Nonempty n] in
theorem Decision.phase (h : Decision V R N H) {F : ℝ → Mat n}
    (hf : Harmonic V F) (s t : ℝ) :
    (H (F s) - H (F t))^2 ≤ N * R * (t-s)^2 := by
  obtain ⟨p,hp,hs,ht⟩ := h.endpoints (hf.physical s) (hf.physical t)
  rw [← hs,← ht]
  exact hp.phase_advantage hf s t (fun i => i.prop)

omit [Nonempty n] in
theorem Decision.rate_bound (h : Decision V R N H) {t u : ℝ}
    (hx : proc V X) (hz : proc V Z) (ht : 1 ≤ t) (hu : u ∈ Set.Icc (0:ℝ) (1/4)) :
    (H (blend X Z (rate t 0)) - H (blend X Z (rate t u)))^2 * t ≤ 32 * N * u^2 := by
  have ha := rate_zero ht
  have hb := rate_mem ht hu
  obtain ⟨p,hp,hs,he⟩ := h.endpoints (hx.blend hz ha.1.le ha.2.le) (hx.blend hz hb.1.le hb.2.le)
  rw [← hs,← he]
  exact hp.rate_advantage hx hz ht hu (fun i => i.prop)

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.Decision.endpoints
#print axioms QuantumLearning.Reset.Reuse.Records.Decision.phase
#print axioms QuantumLearning.Reset.Reuse.Records.Decision.rate_bound
