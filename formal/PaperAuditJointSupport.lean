import PaperAuditJointResponse

/-!
# Every directional choice supports a whole vector of responses
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open StopBridge Reset.Precision
variable {ι E : Type} {n : ι → Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : E → ∀ i, Mat (n i)} {D : ∀ i, E →L[ℝ] Mat (n i)}

variable [Fintype ι] [DecidableEq ι] {Y : Type} [Fintype Y]
  {H : Y → Mat (∀ i, n i)}

theorem response_bound {B : Procedures E} (R : StopBridge.Reference E Y)
    (hb : B Y R.Q) (v : E) :
    ∃ z ∈ attainable B, √(StopFilter.information (observe v R.Q)) ≤ z v := by
  refine ⟨R.gradient (R.normalized v), ⟨Y,_,R.Q,R.normalized v,hb,R.law,
    R.moments (R.normalized_mem v)⟩,?_⟩
  rw [R.info_eq,R.supported]

variable [FiniteDimensional ℝ E]

theorem supports_law {B : Procedures E}
    (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    (hh : ∀ y, (H y).PosSemidef) (ht : Stream.normalized S (∑ y, H y))
    (hb : B Y (fixedLaw H f)) (v : E) :
    ∃ z ∈ attainable B, √(Stream.lawInformation H (fun t : ℝ => f (t • v)) 0) ≤ z v :=
  response_bound (sample hp hf hh ht) hb v

#print axioms response_bound
#print axioms supports_law
end QuantumLearning.Several
