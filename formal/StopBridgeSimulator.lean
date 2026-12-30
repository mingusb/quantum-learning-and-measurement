import StopBridgeAmplified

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

structure Simulator (D A B : Type) [Fintype D] [DecidableEq D] [DecidableEq A] [Fintype B] where
  R : Type
  [reg : Fintype R]
  [eqReg : DecidableEq R]
  κ : Type
  [branches : Fintype κ]
  prep : Matrix (D × R) A ℂ
  post : κ → Matrix B (D × R) ℂ
  isometry : prepᴴ * prep = 1
  complete : ∑ i, (post i)ᴴ * post i = 1

attribute [instance] Simulator.reg Simulator.eqReg Simulator.branches

namespace Simulator

variable (S : Simulator D A B)

def wire (i : S.κ) : Matrix (B × A) (D × D) ℂ :=
  Matrix.of fun u v => ∑ r, S.post i u.1 (v.1,r) * S.prep (v.2,r) u.2

def branch (W : Mat D) (i : S.κ) := S.post i * (channelTail W * S.prep)

def response (W : Mat D) := operator (S.branch W)

def transform : Mat (D × D) →ₗ[ℂ] Mat (B × A) where
  toFun := channelMap S.wire
  map_add' X Y := by simp [channelMap,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' z X := by simp [channelMap,Finset.smul_sum]

omit [Fintype A] [DecidableEq B] in
lemma wire_apply (i : S.κ) (W : Mat D) :
    S.wire i *ᵥ choiKet W = fun u => S.branch W i u.1 u.2 := by
  ext u
  simp only [Matrix.mulVec,dotProduct,wire,Matrix.of_apply,choiKet,branch,
    Matrix.mul_apply,channelTail,Matrix.kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.one_apply,Finset.sum_mul]
  simp
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [Fintype A] [DecidableEq B] in
theorem linear (W : Mat D) : S.transform (choiOp W) = S.response W := by
  change channelMap S.wire (choiOp W) = operator (S.branch W)
  unfold channelMap operator
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [choiOp,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,wire_apply]
  rfl

omit [Fintype A] [DecidableEq B] in
theorem physical {C : Mat (D × D)} (hc : Channel C) : Valid (S.transform C) := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hc
  let P := fun i => channelTail (r:=S.R) (K i) * S.prep
  have hp : ∑ i, (P i)ᴴ * P i = 1 :=
    channel_compose_complete (channelTail_complete hk) S.isometry
  refine ⟨_,inferInstance,compose S.post P,compose_complete S.complete hp,?_⟩
  rw [map_sum,operator,Fintype.sum_prod_type]
  simp_rw [linear]
  rfl

omit [Fintype A] [DecidableEq B] in
theorem valid {W : Mat D} (hw : Wᴴ * W = 1) : Valid (S.response W) := by
  rw [← linear]
  exact S.physical (unitary_channel W hw)

def install (m : ℕ) (U V : Mat D) := S.response (pureGate m U V)

omit [Fintype A] [DecidableEq B] in
theorem install_valid (m : ℕ) {U V : Mat D} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    Valid (S.install m U V) := S.valid (pureGate_unitary hu hv)

end Simulator

theorem obstruction_channel (hm : 2 ≤ m) (hn : 0 < n) {δ : ℝ} (hd : 0 ≤ δ)
    (S : Simulator Qubit Qubit Qubit) :
    ∃ V : Mat Qubit, Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      channelScale m n δ / 38880 ≤
        echoHalfDiamond (echoChannelCopies n (S.install m 1 V))
          (echoChannelCopies n (choiOp (echoTwo m V))) := by
  obtain ⟨V,hv,hb,he⟩ :=
    two_channel_lower hm hn hd S.transform fun _ hc => (S.physical hc).channel
  rw [S.linear] at he
  exact ⟨V,hv,hb,he⟩

#print axioms Simulator.linear
#print axioms Simulator.physical
#print axioms obstruction_channel
end Phase.Radius
