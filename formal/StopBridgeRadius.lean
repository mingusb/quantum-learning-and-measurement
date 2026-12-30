import StopBridgeMinimax

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {δ : ℝ}

theorem state_radius (hm : 2 ≤ m) (hn : 0 < n) (hd : 0 ≤ δ) :
    stateScale m n δ / 38880 ≤ stateRisk m n δ ∧
      stateRisk m n δ ≤ 3/2 * stateScale m n δ := by
  unfold stateRisk
  apply minimax
  · intro e
    exact ⟨e.U,e.unitary,by simpa using hd⟩
  · intro e S V
    exact ⟨div_nonneg (norm_nonneg' _) (by norm_num),
      (installed_valid S m e.unitary V.property.1).bound
        (state_valid e.experiment V.property.1) n⟩
  · obtain ⟨K,_,hk,hh⟩ := common_lower hm
    let e : StateTask m := { D := Qubit, B := Qubit, ι := Qubit, U := 1, unitary := by simp, K := channelSlice K plus, experiment := hk }
    refine ⟨e,fun S => ?_⟩
    obtain ⟨V,hv,hb⟩ := (hh n δ hn hd).1 S
    exact ⟨⟨V,hv⟩,hb⟩
  · intro e
    obtain ⟨S,_,h⟩ := state_upper (by omega : 0 < m) e.experiment e.unitary
    exact ⟨S,fun V => h n δ V.val V.property.1 V.property.2⟩

theorem channel_radius (hm : 2 ≤ m) (hn : 0 < n) (hd : 0 ≤ δ) :
    channelScale m n δ / 38880 ≤ channelRisk m n δ ∧
      channelRisk m n δ ≤ 3/2 * channelScale m n δ := by
  unfold channelRisk
  apply minimax
  · intro e
    exact ⟨e.U,e.unitary,by simpa using hd⟩
  · intro e S V
    exact ⟨distance_nonneg _ _,
      distance_many_le (S.install_valid m e.unitary V.property.1)
        (output_valid (by omega : 0 < m) e.experiment V.property.1) n⟩
  · obtain ⟨K,hk,_,hh⟩ := common_lower hm
    let e : ChannelTask m := { D := Qubit, A := Qubit, B := Qubit, ι := Qubit, U := 1, unitary := by simp, K := K, experiment := hk }
    refine ⟨e,fun S => ?_⟩
    obtain ⟨V,hv,hb⟩ := (hh n δ hn hd).2 S
    exact ⟨⟨V,hv⟩,hb⟩
  · intro e
    obtain ⟨S,_,h⟩ := channel_upper (by omega : 0 < m) e.experiment e.unitary
    exact ⟨S,fun V => (h n δ V.val V.property.1 V.property.2).1⟩

theorem radius (hm : 2 ≤ m) (hn : 0 < n) (hd : 0 ≤ δ) :
    (min 1 (Real.sqrt n * (m*δ)^2) / 38880 ≤ stateRisk m n δ ∧
      stateRisk m n δ ≤ 3/2 * min 1 (Real.sqrt n * (m*δ)^2)) ∧
    (min 1 (n * (m*δ)^2) / 38880 ≤ channelRisk m n δ ∧
      channelRisk m n δ ≤ 3/2 * min 1 (n * (m*δ)^2)) :=
  ⟨state_radius hm hn hd,channel_radius hm hn hd⟩

#print axioms state_radius
#print axioms channel_radius
#print axioms radius
end Phase.Radius
