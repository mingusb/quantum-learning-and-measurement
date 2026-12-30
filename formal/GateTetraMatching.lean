import GateTetraPhysical

/-!
# A memory channel has the same first marginal as a pair of independent channels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports


def restored (M : Sq [level] ℂ) : Mat Port :=
  (3:ℂ)⁻¹ • M.submatrix timesOne.symm timesOne.symm

lemma earlier_restored (M : Sq [level] ℂ) : earlier (restored M) = M := by
  ext i j
  change (3:ℂ) * ((3:ℂ)⁻¹ * M i j) = M i j
  ring

lemma trace_step {X : Mat Port} :
    traceOut (earlier X) = (3:ℂ) • carry D (1:Sq [] ℂ) →
    traceOut X = 1 := by
  intro h
  ext i j
  have hh := congrFun (congrFun h (i,())) (j,())
  have ne : (3:ℂ) ≠ 0 := by norm_num
  rw [earlier,traceOut_smul,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_right_inj' ne] at hh
  simpa [traceOut,timesOne,carry] using hh

lemma restore_channel {M : Sq [level] ℂ} (hm : Causal [level] M) : Channel (restored M) := by
  cases hm with
  | add h hp he =>
    cases h
    refine ⟨(hp.submatrix _).smul (by positivity), trace_step ?_⟩
    rw [earlier_restored]
    simpa only [level,show Fintype.card D = 3 from Fintype.card_fin _,Nat.cast_ofNat] using he

lemma matching_earlier {Z : Mat Space} (h : Causal turns (device Z)) :
    ∃ X Y : Mat Port, Channel X ∧ Channel Y ∧
        traceOut (device Z) = traceOut (device (X ⊗ₖ Y)) := by
  generalize ht : device Z = T at h
  cases h with
  | @add _ _ M _ hm _ he =>
    let X := restored M
    let Y := choiOp (1:Mat D)
    have hx := restore_channel hm
    have hy : Channel Y := unitary_channel _ (by simp)
    refine ⟨X,Y,hx,hy,?_⟩
    rw [he,← earlier_restored M]
    simp only [device,traceOut_smul]
    ext ⟨i,u⟩ ⟨j,v⟩
    have hs : (∑ d : D, Y (d,i) (d,j)) = (1:Mat D) i j := congrFun (congrFun hy.2 i) j
    simp only [X,earlier,times,timesOne,traceOut,Matrix.smul_apply,carry,
      kroneckerMap_apply,submatrix_apply,of_apply,Equiv.coe_fn_mk,smul_eq_mul]
    rw [← Finset.mul_sum,hs]
    rw [show Fintype.card level.output = 3 from Fintype.card_fin _, Nat.cast_ofNat]
    ring

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.earlier_restored
#print axioms QuantumLearning.GateTetra.trace_step
#print axioms QuantumLearning.GateTetra.restore_channel
#print axioms QuantumLearning.GateTetra.matching_earlier

