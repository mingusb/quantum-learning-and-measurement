import StopBridgeMatrixTest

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

theorem unitAmp_trace {C : Mat (D × D)} (hc : Channel C) (X : Mat D) :
    (unitAmpApply C X).trace = X.trace := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hc
  rw [unitAmpApply_kraus]
  exact channelMap_trace hk _

theorem masked_product {C : Mat (D × D)} (hc : Channel C)
    (S : Finset (Fin n)) (M X : Mat D) {r : Ket D} (hr : ‖r‖ = 1) :
    ∏ i, ((if i ∈ S then M else 1) *
      unitAmpApply C (if i ∈ S then X else outerKet r)).trace =
      (M * unitAmpApply C X).trace ^ S.card := by
  calc
    _ = ∏ i, if i ∈ S then (M * unitAmpApply C X).trace else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ S <;> simp [h,unitAmp_trace hc,outer_normal,hr]
    _ = _ := by rw [Finset.prod_ite_mem,univ_inter,prod_const]

theorem selected_test {C B : Mat (D × D)} (hc : Channel C) (hb : Channel B)
    {M X : Mat D} {r : Ket D} (hr : ‖r‖ = 1) (hx : Xᴴ * X = outerKet r)
    (hm : Mᴴ * M ≤ 1) (hj : j ≤ n) :
    ‖(M * unitAmpApply C X).trace ^ j - (M * unitAmpApply B X).trace ^ j‖ / 2 ≤
      echoHalfDiamond (echoChannelCopies n C) (echoChannelCopies n B) := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (s:=univ (α:=Fin n)) (by simpa using hj)
  let Y := fun i => if i ∈ S then X else outerKet r
  let W := fun i => if i ∈ S then M else 1
  have hy (i) : (Y i)ᴴ * Y i = outerKet r := by
    by_cases h : i ∈ S
    · simpa [Y,h] using hx
    simp [Y,h,(outer_positive r).isHermitian.eq,outer_projector hr]
  have hw (i) : (W i)ᴴ * W i ≤ 1 := by
    by_cases h : i ∈ S
    · simpa [W,h] using hm
    simp [W,h]
  have h := tensor_test C B hr hy hw
  unfold W Y at h
  rwa [masked_product hc S M X hr,masked_product hb S M X hr,hs] at h

omit [DecidableEq κ] in
theorem power_coherence {C : Mat (D × D)} (hc : Channel C)
    {K : κ → Mat D} (hk : C = ∑ j, choiOp (K j))
    {U : Mat D} (hu : Uᴴ * U = 1) {r v : Ket D} (hr : ‖r‖ = 1) (hv : ‖v‖ = 1)
    (hj : j ≤ n) :
    ‖1 - ⟪act U v,act (certAmplitude K U r) v⟫_ℂ ^ j‖ / 2 ≤
      echoHalfDiamond (echoChannelCopies n C) (echoChannelCopies n (choiOp U)) := by
  have h := selected_test hc (unitary_channel U hu) hr (ketBra_square hv r)
    (ketBra_contract (unitary_norm hu hr) (unitary_norm hu hv)) hj
  rw [perfect_coherence hu hv hr,one_pow,norm_sub_rev] at h
  have he : (ketBra (act U r) (act U v) * unitAmpApply C (ketBra v r)).trace =
      ⟪act U v,act (certAmplitude K U r) v⟫_ℂ := by rw [hk,coherence]
  rwa [he] at h

#print axioms selected_test
#print axioms power_coherence
end Phase.Radius
