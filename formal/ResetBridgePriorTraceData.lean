import ResetBridgePriorTraceMoment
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

def traceData (S : Mat (B × P) → Sq p' ℂ) (q : Coordinates (Half B × P) κ)
    (E : Mat (Fin n → history p')) (x : κ → ℝ) (i : κ) :=
  traceLikelihood S q E x * part (fun z => Real.log (traceLikelihood S q E z)) x i

theorem traceData_part (g : Packing n S) (E : Mat (Fin n → history p'))
    (q : Coordinates (Half B × P) κ) (x : κ → ℝ) (i : κ) :
    part (traceLikelihood S q E) x i =
      _root_.Phase.rp E (fderiv ℝ (traceFamily n S q) x (Pi.single i 1)) := by
  let L := (_root_.Phase.pairMap E).toContinuousLinearMap
  have hu := ((trace_smooth g q).differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (L ∘ traceFamily n S q) x (Pi.single i 1) = _
  rw [(L.hasFDerivAt.comp x hu).fderiv,ContinuousLinearMap.comp_apply]
  rfl

theorem traceData_total (J : JointMeasure p' n W) (g : Packing n S)
    (hs : ∀ X, Block.Last.Device X → FinitePorts.Physical p' (S X))
    (ha : Admissible (coord q x)) (i : κ) :
    part (traceLikelihood S q (J.op Set.univ)) x i = 0 := by
  let F (_ : Unit) := J.op Set.univ
  have hf : Joint p' (n := n) F := by
    refine ⟨fun _ => J.positive _ MeasurableSet.univ,?_⟩
    simpa only [F,Fintype.sum_unique] using J.total
  let w := Registers.wires (Fin n) (B × P)
  have hu : traceLikelihood S q (J.op Set.univ) =
      likelihood q (jointLaw (measurePacked g hf.1) w) () := by
    funext z
    rw [likelihood,show w = _ from rfl,hf.law g]
    rfl
  have hr := (hf.independent g hs).regular q
  obtain ⟨e,he,_⟩ := hr.local_info _ ha
  rw [hu,likelihood_part hr he]
  simpa only [Fintype.sum_unique] using e.centered i

theorem traceData_centered (J : JointMeasure p' n W) (g : Packing n S) (hu : S 1 = 1)
    (hs : ∀ X, Block.Last.Device X → FinitePorts.Physical p' (S X))
    (ha : Admissible (coord q x)) (i : κ) :
    Integrable (fun y => traceData S q (J.traced.density y) x i) J.traced.reference ∧
      (∫ y, traceData S q (J.traced.density y) x i ∂J.traced.reference) = 0 := by
  let T := fderiv ℝ (traceFamily n S q) x (Pi.single i 1)
  have he : (fun y => traceData S q (J.traced.density y) x i) =ᵐ[J.traced.reference]
      fun y => _root_.Phase.rp (J.traced.density y) T := by
    filter_upwards [trace_reference J g hu q] with y hy
    have hy' := (lt_of_lt_of_le (by positivity) (hy _ ha)).ne'
    have hf : DifferentiableAt ℝ (traceLikelihood S q (J.traced.density y)) x :=
      (_root_.Phase.pairMap _).toContinuousLinearMap.differentiableAt.comp x
        ((trace_smooth g q).differentiable one_ne_zero x)
    exact (log_deriv hf hy' i).trans (traceData_part g _ q x i)
  refine ⟨Integrable.congr ?_ he.symm,?_⟩
  · simp only [_root_.Phase.rp_comm _ T]
    exact (_root_.Phase.pairMap T).toContinuousLinearMap.integrable_comp J.traced.integrable
  rw [integral_congr_ae he,← setIntegral_univ,J.traced.read T MeasurableSet.univ]
  exact (traceData_part g _ q x i).symm.trans (traceData_total J g hs ha i)

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.traceData_total
#print axioms QuantumLearning.Reset.CosinePrior.traceData_centered
