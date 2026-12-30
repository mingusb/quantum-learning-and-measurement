import OrderHeterogeneous

/-!
# Two orders are sufficient and sometimes necessary
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


open QuantumLearning.CombFactor Metrology

theorem branch_norm (v : PairIx → ℂ) {U : Matrix Lab PairIx ℂ} (h : Isometric U)
    (x y z : ℂ) : eval3 ((lastRows v U)ᴴ * lastRows v U) x y z = ∑ i, conj (v i) * v i := by
  rw [eval_layers (F:=(lastRows v U)ᴴ * lastRows v U) (routed_final _),rows_layers h]
  rw [diagonal_conjTranspose,diagonal_mul_diagonal,Matrix.trace]
  simp only [Matrix.diag_apply,diagonal_mul,pair_diag, mul_one]
  rfl

theorem two_normal {B : Matrix ControlLab Ix ℂ} (q : TwoOrders B) : Normal (Bᴴ * B) := by
  obtain ⟨v,w,U,V,p,h,k,rfl⟩ := q
  apply (normal_iff _).2
  intro x y z _ _ _
  have add (A B : CM) : eval3 (A+B) x y z = eval3 A x y z + eval3 B x y z := by
    rw [eval3, Matrix.add_mul,trace_add,eval3,eval3]
  rw [two_gram,add,eval_turn,eval_turn,branch_norm v h,branch_norm w k]
  rw [Prepared,Fintype.sum_sum_type] at p
  exact p

theorem two_values : valuesOf TwoOrders = infoSet jointRaw := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,E,⟨B,M,hB,hM,e⟩,rfl⟩
    obtain ⟨he,hs⟩ := total_effect hM e
    exact ⟨m,E,he,hs.symm ▸ (two_normal hB : Bᴴ * B ∈ jointRaw),rfl⟩
  · rintro _ ⟨m,E,hE,hR,rfl⟩
    have q : Simulates E (fun i => mirror (E i)) := fun i z => eval_mirror _ _ _ _
    exact ⟨m,_,two_simulation (E:=E) ⟨hE,hR⟩,(simulation_fisher q).symm⟩

theorem minimum_orders :
    sSup (valuesOf HasLast) < sSup (valuesOf TwoOrders) ∧
    (2187460/1000000 < sSup (valuesOf TwoOrders) ∧
      sSup (valuesOf TwoOrders) < 2187462/1000000) ∧
    sSup (valuesOf TwoOrders) = best jointRaw := by
  have e : sSup (valuesOf TwoOrders) = best jointRaw := by rw [two_values,best]
  have h := three_calls
  rw [e, ← h.2.2.2.2.2]
  exact ⟨h.2.1.2.trans ((by norm_num : (2177869:ℝ)/1000000 < 2187460/1000000).trans
    h.2.2.1.1), h.2.2.1,rfl⟩

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.branch_norm
#print axioms Phase.ThreeCalls.two_normal
#print axioms Phase.ThreeCalls.two_values
#print axioms Phase.ThreeCalls.minimum_orders

