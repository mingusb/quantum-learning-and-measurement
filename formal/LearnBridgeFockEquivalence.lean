import LearnBridgeFockExposure

/-!
# Equivalence of the measured record and the conditional Wick tree
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

open Wick During
open Wick.Readout (Budget)
open QuantumLearning.Control.Readout (Detector effect state)
open QuantumLearning.Control.Feedback (Instrument action_slide send_comp exitAt enter Stack small_comp)
variable {ι : Type} [Fintype ι] {M G s d : ℝ}
    (A : Budget ι G) (P : Spectrum ι M) (S : Program ι H)

variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {μ : X → Measure Ω} {ν : Measure Y}
    {v : Hold ι H} {V : ∀ x, Joint (Space (D x).Space) H} {A}
open ProbabilityTheory
variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]
open QuantumLearning.Control.Feedback (comp_apply)

theorem Exposure.contour (h : Exposure D A 1 t V μ) (ht : 0 ≤ t)
    (hv : Tracked D A t v V) :
    Tree D A 1 t v μ := by
  induction h with
  | endAt h V S B =>
    refine .endAt h v S B (fun x => ?_) (fun x _ hs => (hv.advance S ht h).event B x hs)
    exact (Exposure.endAt h V S B).finite ht x
  | branch hl hr V S I K tail ih =>
    exact .branch hl hr v S I K (fun y => ih y (ht.trans hl)
      ((hv.advance S ht hl).push (I.stack y)))

theorem physical (h : Tree D A 1 t v μ) (ht : 0 ≤ t) (hv : Tracked D A t v V) :
    Exposure D A 1 t V μ := by
  induction h with
  | @endAt H F _ _ _ _ _ _ _ l h v S B μ hf law =>
    have he : μ = fun x => B.localLaw (transit A (D x) S l 1 (V x)) := by
      funext x
      apply Measure.ext
      intro s hs
      have := hf x
      have hm := (law x s hs).trans (((hv.advance S ht h).event B x hs).symm)
      change (μ x).real s = (B.localLaw (transit A (D x) S l 1 (V x))).real s at hm
      rw [Measure.real,Measure.real,B.local_apply _ hs,ENNReal.toReal_ofReal (sq_nonneg _)] at hm
      rw [B.local_apply _ hs,← hm,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [he]
    exact .endAt h V S B
  | branch hl hr v S I K tail ih =>
    exact .branch hl hr V S I K (fun y => ih y (ht.trans hl)
      ((hv.advance S ht hl).push (I.stack y)))

def Collected (G : ℝ) (D : X → Spectrum ι M) (μ : X → Measure Ω) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H)
    (A : Budget ι G) (u : H), ‖u‖ = 1 ∧
      Exposure D A 1 0 (fun x => atom (vacuum (D x).Space) u) μ

theorem collected_iff : Collected G D μ ↔ Recorded G D μ := by
  constructor
  · rintro ⟨H,nH,iH,cH,dH,A,u,hu,h⟩
    refine ⟨fun x => ⟨?_⟩,H,nH,iH,cH,dH,A,u,hu,h.contour le_rfl (Tracked.start hu)⟩
    rw [h.mass le_rfl,atom_norm,vacuum_norm,hu,one_mul,one_pow,ENNReal.ofReal_one]
  rintro ⟨-,H,nH,iH,cH,dH,A,u,hu,h⟩
  exact ⟨H,nH,iH,cH,dH,A,u,hu,physical h le_rfl (Tracked.start hu)⟩

#print axioms physical
#print axioms collected_iff

end Boson
end QuantumLearning.Stationary
