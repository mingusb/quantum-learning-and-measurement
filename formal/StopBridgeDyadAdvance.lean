import StopBridgeDyadQuantum
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

variable {ι : Type} [Fintype ι] {depth : ι → ℕ} {β : ι → Type}
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {C : ∀ i, Operation (Fin (depth i) → A) (β i)}

open Declared
variable [DecidableEq B] {X : E → Mat B}
    {Y : ∀ i, E → Mat (β i)} {P : ι → Ω → E → ℝ} {z b : ℝ}


theorem advance (hx : Regular (line v X)) (hy : ∀ i, Regular (line v (Y i)))
    (ht : ∀ t, ∑ i, mass (line v (Y i)) t = 1) (u : ι → ℝ)
    (hb : ∑ i, qfi (line v (Y i)) ≤ b * ∑ i, mass (line v (Y i)) 0 * u i)
    (hn : ∀ i, Assessment v (fun x => X x ⊗ₖ Y i x) (P i) (b * (z - u i))) :
    Assessment v X (marginal P) (b * z) := by
  have hs := fun i => (hn i).smooth
  let g := line v X
  let w := fun i => line v (Y i)
  refine ⟨merge_smooth hs,fun t => ?_,(merge_information hs).trans ?_⟩
  · change ∑ y, ∑ i, observe v (P i) y t = _
    rw [sum_comm]
    refine (sum_congr rfl fun i _ => (hn i).total t).trans ?_
    change ∑ i, mass (attach g (w i)) t = mass g t
    simp only [g,w,fun i => mass_attach (line v X) (hy i),← Finset.mul_sum,ht,mul_one]
  · refine (sum_le_sum fun i _ => (hn i).bound).trans ?_
    change ∑ i, (qfi (attach g (w i)) + mass (attach g (w i)) 0 * (b * (z - u i))) ≤ _
    dsimp only [g,w]
    rw [sum_add_distrib,archive_additivity hx hy ht]
    simp only [fun i => mass_attach (line v X) (hy i),mul_assoc,← Finset.mul_sum,add_assoc]
    rw [← mul_add]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (hx.mass_nonneg 0)
    refine (add_le_add_left hb _).trans_eq ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ i, mass (line v (Y i)) 0 * (b*z) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

theorem Valid.advance (h : Valid V depth C) (s : Surface V f D) (hx : Regular (line v X))
    (hl : ∀ i, depth i ≤ m)
    (hn : ∀ i, Assessment v (fun x => X x ⊗ₖ output depth C f i x) (P i)
      (factor m * (z - allInfo V f D v (depth i)))) :
    Assessment v X (marginal P) (factor m * z) :=
  Dyadic.advance hx (output_regular s v) (h.total s v) (fun i => allInfo V f D v (depth i))
    (h.quantum s v hl) hn

#print axioms advance
#print axioms Valid.advance
end QuantumLearning.StopBridge.Dyadic
