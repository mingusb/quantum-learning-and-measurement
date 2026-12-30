import StopBridgeMeasuredProcess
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
namespace Schedules
open QuantumLearning.Reset.Precision
variable {I : Type} {Q : I → Submodule ℝ (E → ℝ)} {S : Set (List I)} {i : I}
  {B : Declared.Blocks I E} [DecidableEq α]
open QuantumLearning.StopBridge.Dyadic
variable {A : Type} [Fintype A] [DecidableEq A] {V : Submodule ℝ (Mat A)}
  {f : E → Mat A} {F : Set (List ℕ)} {n m : ℕ}
namespace Stop
variable [Fintype ι] {d : ι → ℕ} {M : ∀ i, Report (Fin (d i) → A)}
def Realizable (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ))
    (P : Ω → E → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Program V f Ω F (fun _ => X) P

theorem realizable_iff (hf : ∀ x, proc V (f x)) (hs : F.Finite) :
    Realizable V f F P ↔ Feasible V f F P := by
  constructor
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,h.reduce hf hs fun _ => hx⟩
  · rintro ⟨α,_,_,X,hx,ht,h⟩
    exact ⟨α,_,_,X,hx,ht,Program.finite h⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {D : E →L[ℝ] Mat A} {v : E}

def declared (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ)) (v : E) :=
  sSup {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
    Schedules.Realizable (blocks V f) F P ∧ z = earned P v}

def stopped (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ)) (v : E) :=
  sSup {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
    Realizable V f F P ∧ earned P v = z}

theorem declared_eq (hf : ∀ x, proc V (f x)) (hs : F.Finite) (v : E) :
    declared V f F v = optimum V f F v := by
  simp only [declared,laboratory hf hs,optimum,archiveValues]

theorem stopped_eq (hf : ∀ x, proc V (f x)) (hs : F.Finite) (v : E) :
    stopped V f F v = information V f F v := by
  simp only [stopped,realizable_iff hf hs,information,Dyadic.values]

variable [Nonempty A]

theorem price (s : Surface V f D) (hs : Reset.Schedules m F) (v : E) :
    declared V f F v ≤ stopped V f F v ∧
      stopped V f F v ≤ (2 * ((1+m.log2 : ℕ) : ℝ)) * declared V f F v := by
  rw [declared_eq s.valid hs.finite,stopped_eq s.valid hs.finite]
  exact Dyadic.price s hs v

theorem ratio (s : Surface V f D) (hs : Reset.Schedules m F)
    (hp : 0 < declared V f F v) :
    1 ≤ stopped V f F v / declared V f F v ∧
      stopped V f F v / declared V f F v ≤ 2 * ((1+m.log2 : ℕ) : ℝ) :=
  ⟨(one_le_div hp).mpr (price s hs v).1,(div_le_iff₀ hp).mpr (price s hs v).2⟩

theorem zero (s : Surface V f D) (hs : Reset.Schedules m F)
    (hp : declared V f F v = 0) : stopped V f F v = 0 := by
  have hh := price s hs v
  rw [hp,mul_zero] at hh
  exact le_antisymm hh.2 hh.1

#print axioms realizable_iff
#print axioms price
#print axioms ratio
#print axioms zero
end Stop
end Schedules
end MeasurablePolicy
end QuantumLearning.StopBridge
