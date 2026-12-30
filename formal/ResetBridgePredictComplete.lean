import ResetBridgePredictInstrument
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}
variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {C : ∀ i, Operation A (K i)} {φ : ι → Mat A →ₗ[ℂ] Mat G}

omit [Nonempty A] [Fintype ι] in
theorem represent_cp (hp : ∀ i, Block.Last.CP (φ i)) :
    ∃ C : ι → Operation A G, ∀ i X, (C i).push X = φ i X := by
  choose D hd using fun i => (hp i).kraus
  exact ⟨fun i => ⟨_,inferInstance,D i⟩,fun i X => (hd i X).symm⟩

omit [Nonempty A] in
theorem completely_positive (hp : ∀ i, Block.Last.CP (φ i))
    (ht : ∀ X, proc V X → ∑ i, (φ i X).trace = 1)
    (hx : proc V X) (hy : proc V Y) (h : Accuracy (single V) X Y ε) :
    (∑ i, traceNorm (φ i (Y-X)))/2 ≤ ε := by
  obtain ⟨C,he⟩ := represent_cp hp
  have hc : Instrument V C := fun X hx => by simp only [he,ht X hx]
  simpa only [map_sub,he] using hc.trace_bound hx hy h

open QuantumLearning.CombFactor

theorem port_instrument {p : List Port} (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    {φ : ι → Sq p ℂ →ₗ[ℂ] Mat G} (hφ : Ports.Instrument (Ports.Causal p) φ)
    {x y : Sq p ℂ} (hx : proc (portSpace p) x) (hy : proc (portSpace p) y)
    (ht : tAll (portSpace p) 1 x y ≤ ε) :
    (∑ i, Block.Lower.traceNorm (φ i (y-x)))/2 ≤ ε := by
  let _ := history_nonempty p hi ho
  exact completely_positive hφ.1
    (fun x he => hφ.2 x ((Ports.Causal.iff_affine hi ho).mpr he))
    hx hy ((single_iff (portSpace_traceless p) hx hy).mpr ht)

theorem port_output {p : List Port} (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    {g : Register} (T : Tester p g) {x y : Sq p ℂ}
    (hx : proc (portSpace p) x) (hy : proc (portSpace p) y)
    (ht : tAll (portSpace p) 1 x y ≤ ε) :
    Block.Lower.traceNorm (terminal T y - terminal T x)/2 ≤ ε := by
  let _ := history_nonempty p hi ho
  have h := (single_iff (portSpace_traceless p) hx hy).mpr ht
  exact h.quantum (terminal_readable hi ho T) ((hy.1.mul_mul_conjTranspose_same _).isHermitian.sub
    (hx.1.mul_mul_conjTranspose_same _).isHermitian)

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.represent_cp
#print axioms QuantumLearning.Reset.CalibrationDecisions.completely_positive
#print axioms QuantumLearning.Reset.CalibrationDecisions.port_instrument
#print axioms QuantumLearning.Reset.CalibrationDecisions.port_output
