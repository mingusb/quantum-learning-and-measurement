import ResetBridgeRenewRenewal
open Matrix Finset _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
variable {ι : Type} [Fintype ι] {depth : ι → ℕ} {β : ι → Type}
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {C : ∀ i, Operation (Fin (depth i) → A) (β i)}

def masses (depth : ι → ℕ) (C : ∀ i, Operation (Fin (depth i) → A) (β i))
    (f : E → Mat A) (v : E) (i : ι) := mass (line v (output depth C f i)) 0

omit [Nonempty A] [Fintype ι] [∀ i, DecidableEq (β i)] in
lemma masses_nonneg (s : Surface V f D) (v : E) (i : ι) :
    0 ≤ masses depth C f v i := (output_regular s v i (C := C)).mass_nonneg _

omit [Nonempty A] [DecidableEq A] in
lemma measured_gain {H : ∀ i, β i → Mat (β i)} (hh : ∀ i, POVM (H i))
    (f : E → Mat A) (v : E) (m : ℕ) :
    gain (base (depth := fun z : Sigma β => depth z.1) (effects depth C H) (f 0))
      (fun z : Sigma β => depth z.1) m = gain (masses depth C f v) depth m := by
  refine sum_congr rfl fun j _ => congrArg Real.sqrt ?_
  rw [survival,survival,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  by_cases hi : j < depth i
  · simp only [ite_eq_left hi]
    unfold masses mass StopBridge.line
    rw [zero_smul]
    exact measure_total hh (fun _ => f 0) i (C := C)
  · simp only [ite_eq_right hi,sum_const_zero]

theorem quantum (h : Valid V depth C) (s : Surface V f D) (v : E)
    (hl : ∀ i, 0 < depth i) (hm : ∀ i, depth i ≤ m) (hb : 0 < b) :
    (∑ i, qfi (line v (output depth C f i))) ≤
      6 * (allInfo V f D v b / b) *
        (mean (masses depth C f v) depth + gain (masses depth C f v) depth m ^ 2 / b) := by
  choose H hh he using fun i => (output_regular s v i (C := C)).measured
  have hi := six (h.measured hh) s v (fun z => hl z.1) (fun z => hm z.1) hb
  rw [measured_info,mean,measured_cost hh f v (fun i => (i:ℝ)),measured_gain hh f v] at hi
  simpa only [he,mean,masses] using hi

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.measured_gain
#print axioms QuantumLearning.Reset.Renewal.quantum
