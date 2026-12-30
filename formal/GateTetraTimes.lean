import GateTetraBipolar
import ResetBridgeCombCausal

/-!
# Relating the two-call ordering to ordinary deterministic processes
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

abbrev level : QuantumLearning.CombFactor.Port := ⟨⟨D⟩,⟨D⟩⟩
abbrev turns := [level,level]
abbrev headReg := history [level]
abbrev fullReg := history turns

def times : fullReg ≃ Space where
  toFun t := ((t.2.2.1,t.2.2.2.1),(t.1,t.2.1))
  invFun i := (i.2.1,i.2.2,i.1.1,i.1.2,())
  left_inv _ := rfl
  right_inv _ := rfl

def timesOne : headReg ≃ Port where
  toFun t := (t.1,t.2.1)
  invFun i := (i.1,i.2,())
  left_inv _ := rfl
  right_inv _ := rfl

def device (X : Mat Space) : Sq turns ℂ := (9:ℂ) • X.submatrix times times
def earlier (X : Mat Port) : Sq [level] ℂ := (3:ℂ) • X.submatrix timesOne timesOne

lemma earlier_causal {X : Mat Port} (h : Channel X) : Causal [level] (earlier X) := by
  apply Causal.add Causal.start
  · exact (h.1.submatrix _).smul (by norm_num)
  rw [earlier,traceOut_smul]
  change (3:ℂ) • _ = ((Fintype.card D:ℕ):ℂ) • _
  rw [show Fintype.card D = 3 from Fintype.card_fin _,Nat.cast_ofNat]
  congr 1
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  have hh := congrFun (congrFun h.2 i) j
  simpa [traceOut,timesOne,carry] using hh

lemma device_psd {Z : Mat Space} (h : Z.PosSemidef) : (device Z).PosSemidef :=
  (h.submatrix _).smul (by norm_num)

lemma pair_causal {X Y : Mat Port} (hx : Channel X) (hy : Channel Y) :
    Causal turns (device (X ⊗ₖ Y)) := by
  apply Causal.add (p:=level) (earlier_causal hx) (device_psd (hx.1.kronecker hy.1))
  rw [device,traceOut_smul]
  change (9:ℂ) • _ = ((Fintype.card D:ℕ):ℂ) • _
  rw [show Fintype.card D = 3 from Fintype.card_fin _,Nat.cast_ofNat]
  ext ⟨i,u⟩ ⟨j,v⟩
  have he : (∑ d : D, Y (d,i) (d,j)) = (1:Mat D) i j := congrFun (congrFun hy.2 i) j
  simp only [earlier,times,timesOne,traceOut,Matrix.smul_apply,carry,
    kroneckerMap_apply,submatrix_apply,of_apply,Equiv.coe_fn_mk,smul_eq_mul]
  rw [← Finset.mul_sum,he]
  ring

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.earlier_causal
#print axioms QuantumLearning.GateTetra.device_psd
#print axioms QuantumLearning.GateTetra.pair_causal

