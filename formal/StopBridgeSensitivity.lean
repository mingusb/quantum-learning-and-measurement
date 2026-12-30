import StopBridgeJointRecord
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {K : Y → Matrix I (Slots n D) ℂ}

def weights (K : Y → Matrix I (Slots n D) ℂ) (u : Y × I) (s : Slots n D) :=
  K u.1 u.2 s * productKet n (1:Mat D) s

omit [Fintype X] [Fintype I] [Fintype Y] in
theorem fault_expand (K : Y → Matrix I (Slots n D) ℂ) (A : X → D → ℕ)
    (x : X) (u : Y × I) :
    fault K A x u = arcValue (weights K u) (exposure n A) x := by
  funext z
  simp only [fault,row,mulVec,dotProduct,gate_product,arcValue,weights,mul_assoc]

theorem joint_record (ht : JointTester H) (hK : ∀ y, H y = (K y)ᴴ * K y)
    (ha : Balanced A h) :
    PolynomialRecord (row K 1) (fault K A) (fun _ => n) h := by
  exact word_record (Ω:=fun _ => Slots n D) (weights K) (fun _ => exposure n A)
    (fun _ => rfl) (fault_expand K A) (fun _ s => ha.total s)
    (normalized_rows ht hK 1 (by simp))
    (fun x _ hz => normalized_rows ht hK _ (gate_unitary (A x) hz))

theorem joint_sensitivity (ht : JointTester H) (ha : Balanced A h) :
    (∑ x, information (fun t => affinity (law H 1) (law H (gate (A x) (circle t))))) ≤
      ENNReal.ofReal ((h:ℝ) * n) := by
  obtain ⟨K,hK⟩ := decompose ht
  have recd := joint_record ht hK ha
  have p := recd.coarse
  rw [recd.fixed n (fun _ => rfl)] at p
  simpa only [squareLaw,altLaw,fault,show law H = fun V y => ∑ i, ‖row K V (y,i)‖^2 from
    funext fun V => funext (law_row hK V)] using p

theorem joint_actual (ht : JointTester H) (hK : ∀ y, H y = (K y)ᴴ * K y)
    (ha : Balanced A h) :
    (∑ x, weighted (fun t => divergence (squareLaw (row K 1))
      (altLaw (fault K A) x (circle t)))) ≤ ENNReal.ofReal (2 * (h:ℝ) * n) :=
  (joint_record ht hK ha).actual_fixed n (fun _ => rfl)

#print axioms joint_record
#print axioms joint_sensitivity
#print axioms joint_actual
end Phase.Certification.Integrated
