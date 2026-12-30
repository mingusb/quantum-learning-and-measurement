import StopBridgeMeasuredExtended
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
open WordFamily StopHull StopTail
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq α] {T : Layout E}
variable {b : Block E} {child : Fin b.count → Layout E}
namespace Extended

def PhysicalLaw (T : Layout E) (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Extended Ω T (fun _ => X) P

theorem physical_iff : PhysicalLaw T P ↔ Physical T P := by
  constructor
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,h.reduce fun _ => hx⟩
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,of_policy (finite h)⟩

def experiments (T : Layout E) : Procedures E := fun _ _ P => PhysicalLaw T P

theorem experiments_eq (T : Layout E) : experiments T = T.all :=
  funext fun _ => funext fun _ => funext fun _ => propext physical_iff

theorem upper (h : PhysicalLaw T P) (v : E) :
    Smooth (observe v P) ∧ (∀ t, ∑ i, observe v P i t = 1) ∧
      StopFilter.information (observe v P) ≤ T.value v :=
  (physical_iff.mp h).upper v

variable [FiniteDimensional ℝ E]

theorem optimal (T : Layout E) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      PhysicalLaw T P ∧ StopFilter.information (observe v P) = z} (T.value v) := by
  simpa only [physical_iff] using T.optimal v

theorem precision (T : Layout E) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → T.value v ≤ T.value w) ∧
      ((T.value v = 0 ∧ risks (experiments T) g = ∅) ∨
       (0 < T.value v ∧ IsLeast (risks (experiments T) g) (1 / T.value v) ∧
         1 / T.value v ∈ risks (Draw T.simple) g)) := by
  rw [experiments_eq]
  exact T.precision g hg


theorem attain (T : Layout E) {g : E →L[ℝ] ℝ} {v : E} (hv : g v = 1)
    (hp : 0 < T.value v) (hm : ∀ w, g w = 1 → T.value v ≤ T.value w) :
    ∃ (ι : Type) (_ : Fintype ι) (Ω : ι → Type) (_ : ∀ i, Fintype (Ω i))
      (w : ι → ℝ) (P : ∀ i, Ω i → E → ℝ) (Y : (Σ i, Ω i) → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ E + 1 ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, QubitTree T (P i)) ∧ PhysicalLaw T (mixed w P) ∧ Calibrated (mixed w P) Y g ∧
      risk (mixed w P) Y = 1 / T.value v := by
  simpa only [physical_iff] using T.attaining_design hv hp hm

#print axioms physical_iff
#print axioms optimal
#print axioms precision
#print axioms attain
end Extended
end MeasurablePolicy
end QuantumLearning.StopBridge
