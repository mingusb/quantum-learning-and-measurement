import LearnBridgeFockMarked

/-!
# Factoring the system and bath matrix elements at the same ordered stamps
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
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)
open Wick.Receiver (stock)

theorem enlarged_product (k : ℕ) (l : List (Stamp ι)) :
    (enlarged P R k).product l (seed P R) =
      (scale M k : ℂ)⁻¹ ^ (marked l).length •
        atom (wordKet (sample P) k (marked l)) (R.product l R.input) := by
  induction l with
  | nil =>
    rw [show (marked ([] : List (Stamp ι))).length = 0 from rfl,pow_zero,one_smul]
    rfl
  | cons x l ih =>
    rw [Receiver.product_cons,Receiver.product_cons]
    change (enlarged P R k).factor x.label x.date ((enlarged P R k).product l (seed P R)) = _
    rw [ih,map_smul]
    rcases x with ⟨_|a,t⟩
    · rw [show (enlarged P R k).factor none t = send (E := Space P.Space) R.observe from rfl,
        send_atom]
      rfl
    change _ • ((enlarged P R k).factor (some a) t _) = _
    rw [enlarged_factor,smul_smul,show marked (⟨some a,t⟩::l) =
      (⟨some a,t⟩ : Stamp ι)::marked l from rfl,List.length_cons,pow_succ]
    rfl

theorem enlarged_word (k : ℕ) (u : Row (Slot ι) n) (t : Row ℝ n) :
    (enlarged P R k).word (stamps u t) =
      (scale M k : ℂ)⁻¹ ^ n *
        (moment (sample P) k (stamps u t) * R.word (stamps u t)) := by
  change inner ℂ (seed P R) ((enlarged P R k).product (stock (stamps u t)) (seed P R)) = _
  rw [enlarged_product,marked_length,marked_sorted,inner_smul_right,seed,atom_inner]
  rfl

#print axioms enlarged_product
#print axioms enlarged_word

end Boson
end QuantumLearning.Stationary
