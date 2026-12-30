import ResetBridgePriorTraceScore
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {q : Coordinates (Half B × P) κ} {p : Source B P → Set W → ℝ}
  {u : W → I} {h M : ℝ} {t : W → κ → ℝ}
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p' : List Port} {S : Mat (B × P) → Sq p' ℂ}
variable {H : Mat (Half B × P)} {x : κ → ℝ}
omit [Nonempty B] [Nonempty P]

variable {D : Type} [Fintype D] [DecidableEq D]

def traceVector (a : κ → ℝ) (E : Mat D) : Option κ → Mat D
  | none => E
  | some i => a i • E

omit [Fintype κ] [DecidableEq κ] [Fintype D] [DecidableEq D] in
theorem traceVector_scale (a : κ → ℝ) (E : Mat D) (w : ℝ) :
    traceVector a (w • E) = w • traceVector a E := by
  ext j
  cases j with
  | none => rfl
  | some i => simp only [Pi.smul_apply,traceVector,smul_comm w]

omit [DecidableEq κ]
theorem traceVector_integrable (J : JointMeasure p' n W)
    (ht : Measurable t) (hm : ∀ y, t y ∈ box κ M) :
    Integrable (fun y => traceVector (t y) (J.traced.density y)) J.traced.reference := by
  apply integrable_pi_iff.mpr
  intro j
  cases j with
  | none => exact J.traced.integrable
  | some i =>
    have hi := (measurable_pi_apply i).comp ht
    have hb : ∀ᵐ y ∂J.traced.reference, ‖t y i‖ ≤ M :=
      Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (mem_box.mp (hm y) i)
    exact J.traced.integrable.bdd_smul (φ := fun y => t y i) M hi.aestronglyMeasurable hb

def traceMap (Z : κ → Mat D) (x : κ → ℝ) : (Option κ → Mat D) →L[ℝ] ℝ :=
  ∑ i, (_root_.Phase.pairMap (Z i)).toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (some i) - x i • ContinuousLinearMap.proj none)

theorem traceMap_eq (Z : κ → Mat D) (x a : κ → ℝ) (E : Mat D) :
    traceMap Z x (traceVector a E) = ∑ i, _root_.Phase.rp (Z i) (a i • E - x i • E) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (traceVector a E)
  change L (traceMap Z x) = _
  rw [traceMap,map_sum]
  rfl

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.traceVector_integrable
#print axioms QuantumLearning.Reset.CosinePrior.traceMap_eq
