import ResetBridgePredictVariation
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

def Readable (B : Procedures (Mat A)) (U : Mat A → Mat G) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (H : Ω → Mat G), POVM H →
    B Ω (fun y X => rp (H y) (U X))

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Readable.trace (hr : Readable B Y') (hx : Laws B X) :
    (Y' X).trace.re = 1 := by
  have hp : POVM (fun _ : Unit => (1 : Mat G)) :=
    ⟨fun _ => Matrix.PosSemidef.one,by simp⟩
  simpa [rp] using (hx _ _ (hr Unit _ hp)).2

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Accuracy.quantum (h : Accuracy B X Y ε) (hr : Readable B Y')
    (hj : (Y' Y - Y' X).IsHermitian) : traceNorm (Y' Y - Y' X)/2 ≤ ε := by
  obtain ⟨F,K,hf,hk,he,ha⟩ := Testing.compressed_attained Matrix.PosSemidef.one hj
  have hp : POVM (fun y : Bool => if y then F else K) := by
    refine ⟨?_,by simpa using he⟩
    rintro (_|_) <;> assumption
  have hs := h.total_variation (hr _ _ hp)
  rw [Testing.compressedNorm,CFC.sqrt_one,Matrix.one_mul,Matrix.mul_one,rp_sub,rp_sub] at ha
  rw [← ha]
  simpa [variation] using hs

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Accuracy.outcome (h : Accuracy B X Y ε) (hr : Readable B Y')
    {F : Mat G} (hf : F.PosSemidef) (hk : (1-F).PosSemidef) :
    |rp F (Y' Y) - rp F (Y' X)| ≤ ε := by
  have hp : POVM (fun y : Bool => if y then F else 1-F) := by
    refine ⟨?_,by simp⟩
    rintro (_|_) <;> assumption
  have hs := h.bound (hr _ _ hp) (d := fun i => if i then 1 else 0)
    (by rintro (_|_) <;> simp)
  simpa [expect] using hs

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.Readable.trace
#print axioms QuantumLearning.Reset.CalibrationDecisions.Accuracy.quantum
#print axioms QuantumLearning.Reset.CalibrationDecisions.Accuracy.outcome
