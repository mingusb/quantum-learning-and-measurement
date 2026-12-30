import OrderAllThree

/-!
# One, two and three passes on ordinary Choi matrices
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


variable {Ω : Type} [Fintype Ω]

theorem short_full (H : Ω → Device) (p : ∀ i, (H i).PosSemidef)
    (n : ∀ X : Device, Fits X → ((∑ i, H i) * X).trace = 1) :
    ∃ (v : Bit → ℂ) (M : Ω → Mat Bit), Prepared v ∧ Observable M ∧
      ∀ y (z : ℂ), (M y * (diagonal v * qubit z * (diagonal v)ᴴ)).trace =
        (H y * ordinary (qubit z)).trace := by
  have h (z : ℂ) (hz : ‖z‖ ≤ 1) : ((∑ i, cut (H i)) * qubit z).trace = 1 := by
    rw [cut_sum,← cut_law]
    exact n _ (physical_qubit hz)
  obtain ⟨v,M,hv,hM,e⟩ := one_call _ (fun i => cut_psd (p i)) h
  exact ⟨v,M,hv,hM,fun y z => by rw [e,cut_law]⟩

theorem edge_pair (i j : PairIx) : topBit i = topBit j ∧ botBit i = botBit j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem pair_choi (x y : ℂ) :
    tensor2 (ordinary (qubit x)) (ordinary (qubit y)) = ordinary (pairState x y) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [basis_choi,tensor2,Matrix.of_apply,ports,pairState,ite_mul,zero_mul,mul_ite,
    mul_zero,← ite_and]
  congr 1
  simp only [← edge_pair i k, ← edge_pair j l]
  apply propext
  tauto

theorem pair_full (H : Ω → Mat DoublePin) (p : ∀ i, (H i).PosSemidef)
    (n : ∀ X Y : Device, Fits X → Fits Y → ((∑ i, H i) * tensor2 X Y).trace = 1) :
    ∃ (v : PairIx → ℂ) (M : Ω → Mat PairIx), Prepared v ∧ Observable M ∧
      ∀ i (x y : ℂ), (M i * (diagonal v * pairState x y * (diagonal v)ᴴ)).trace =
        (H i * tensor2 (ordinary (qubit x)) (ordinary (qubit y))).trace := by
  have h : twoNormal (∑ i, cut (H i)) := by
    intro x y hx hy
    rw [cut_sum,← cut_law,← pair_choi]
    exact n _ _ (physical_qubit hx) (physical_qubit hy)
  obtain ⟨v,M,hv,hM,e⟩ := two_calls _ (fun i => cut_psd (p i)) h
  exact ⟨v,M,hv,hM,fun i x y => by rw [e,pair_choi,cut_law]⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.short_full
#print axioms Phase.ThreeCalls.edge_pair
#print axioms Phase.ThreeCalls.pair_choi
#print axioms Phase.ThreeCalls.pair_full

