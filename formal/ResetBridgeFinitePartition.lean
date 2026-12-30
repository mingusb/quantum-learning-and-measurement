import ResetBridgeFiniteOutcome
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}
variable {q : List Port} {H' K' : Sq (a :: p) ℂ}
  {i : a.input} {o : a.output}
open scoped Classical
open MeasureTheory
variable {δ : ℝ} {Y' : I → Sq p ℂ}
open scoped ENNReal
variable {s : Set I} {u : I → Ω}

namespace JointMeasure

variable (J : JointMeasure p n I)

def coarse (u : I → Ω) (y : Ω) := J.op {x | u x = y}

omit [Fintype Ω] [MeasurableSpace I] in
lemma fibers (u : I → Ω) (s : Finset Ω) :
    (s : Set Ω).PairwiseDisjoint (fun y => {x | u x = y}) := by
  rintro y _ z _ h
  exact Set.disjoint_left.mpr fun _ hy hz => h ((Eq.symm hy).trans hz)

lemma coarse_joint (hu : ∀ y, MeasurableSet {x | u x = y}) :
    Joint p (J.coarse u) := by
  refine ⟨fun y => J.positive _ (hu y),?_⟩
  have ht : (⋃ y ∈ (Finset.univ : Finset Ω), {x | u x = y}) = Set.univ := by
    ext x
    simp
  unfold coarse
  rw [← VectorMeasure.of_biUnion_finset (fibers _ _) (fun y _ => hu y),ht]
  exact J.total

lemma coarse_chance (hu : ∀ y, MeasurableSet {x | u x = y})
    (hz : Physical p Z) (G : Ω → Prop) :
    Block.Learn.chance (productLaw (J.coarse u) Z) G =
      (J.law Z hz).real {x | G (u x)} := by
  let A := Finset.univ.filter G
  have he : {x | G (u x)} = ⋃ y ∈ A, {x | u x = y} := by
    ext x
    simp [A]
  rw [he, measureReal_biUnion_finset (fibers _ _) (fun y _ => hu y)]
  unfold Block.Learn.chance
  exact Finset.sum_congr rfl fun y _ => (J.result hz (hu y)).symm

theorem approximate (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hy : ∀ y, Physical p (Y' y)) (hm : Measurable Y') (hd : 0 < δ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (F : Ω → Mat (Fin n → history p)) (C : Ω → Sq p ℂ),
      Joint p F ∧ (∀ b, Physical p (C b)) ∧
      ∀ X (hx : Physical p X), (J.law X hx).real {y | Forecast p X (Y' y) ε} ≤
        Block.Learn.chance (productLaw F X) (fun b => Forecast p X (C b) (ε+δ)) := by
  obtain ⟨Ω,_,u,C,hu,hc,h⟩ := finite_cover hi ho hy hm hd
  refine ⟨Ω,inferInstance,J.coarse u,C,J.coarse_joint hu,hc,?_⟩
  intro X hx
  rw [J.coarse_chance hu hx]
  refine measureReal_mono ?_
  intro y he
  exact Forecast.approx he (hy y) (hc (u y)) (h y).le

end JointMeasure

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.JointMeasure.coarse_joint
#print axioms QuantumLearning.Reset.FinitePorts.JointMeasure.coarse_chance
#print axioms QuantumLearning.Reset.FinitePorts.JointMeasure.approximate
