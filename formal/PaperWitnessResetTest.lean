import PaperWitnessReuse
import ResetBridgeLocalList
import ResetBridgePhysical

/-! Two distinct devices for the binary test. A two-parameter local model for the same port. -/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.ResetTest

open Devices Reuse CombFactor Reset Reset.Precision StopBridge

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem center : mid (X 0) (Y 0) = 1 := by
  norm_num [mid,X,Y,state,Set.mem_Ioo]
  module

theorem difference : Y 0 - X 0 = D 0 := by
  norm_num [X,Y,state,Set.mem_Ioo]
  module

def value (b : Bool) : ℝ := if b then 1 else 0

theorem moments {n : Type} [Fintype n] [DecidableEq n] (H : Bool → Mat n) :
    Reset.second H value = H true ∧ Reset.moment H value = H true := by
  have ht : value true = 1 := rfl
  have hf : value false = 0 := rfl
  simp only [Reset.second,Reset.moment,Fintype.sum_bool,ht,hf,one_pow,zero_pow
    (by decide : (2:ℕ) ≠ 0),one_smul,zero_smul,add_zero,and_self]

theorem effect_mass : rp (1 : Mat Devices.Bit) (effects true) = 1/2 := by
  simp only [rp,one_mul,effects,trace_diagonal]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num

theorem normalization : rp (1 : Mat Devices.Bit) (Reset.second effects value) ≤ 1/((2:ℕ):ℝ) := by
  rw [(moments effects).1,effect_mass]
  norm_num

theorem legal_report : legal (S 0) 1 2 effects value := by
  refine ⟨measurement.1,measurement.2,?_,?_⟩
  · intro b
    cases b <;> norm_num [value]
  exact normalization

theorem trial : rp (D 0) (Reset.moment effects value) = 1/2 := by
  rw [(moments effects).2]
  norm_num [rp,D,Devices.slope,Z,effects,diagonal_mul_diagonal,trace_diagonal,
    Fintype.sum_prod_type,Fintype.sum_bool]

theorem cap_witness : 1/2 ≤ reportCap (S 0) 1 (D 0) 2 :=
  trial.symm.trans_le ((le_abs_self _).trans (cap_bound (traceFree 0)
    (proc_one (S 0)).1 (D 0) legal_report))

theorem live_report : 1 ≤ reportValue (S 0) (mid (X 0) (Y 0)) (Y 0-X 0) 2 := by
  rw [center,difference,reportValue]
  exact le_trans (show 1 ≤ ((2:ℕ):ℝ) * (1/2) by norm_num)
    (mul_le_mul_of_nonneg_left cap_witness (by norm_num))

theorem physical_gain {c d : Circuit (P 0)} (hc : c.ValidAt 1) (hd : d.ValidAt 1)
    (hx : c.scaled 1 = X 0) (hy : d.scaled 1 = Y 0) :
    ∃ q, Reset.Physical (P 0) 2 L q ∧ 1/30 ≤ q d 1 - q c 1 := by
  obtain ⟨q,hq,⟨gain,_⟩,_⟩ := physical_reset (input 0) (output 0) hc hd
    (show 0 < (2:ℕ) by decide) schedules
  rw [hx,hy] at gain
  rw [min_eq_right (le_trans (by norm_num) live_report)] at gain
  exact ⟨q,hq,le_trans (by norm_num) gain⟩

theorem reset_gain :
    ∃ q, Reset.Physical (P 0) 2 L q ∧
      1/30 ≤ q (device (1/2) 0) 1 - q (device (-(1/2)) 0) 1 :=
  physical_gain (device_spec _ _ _).1 (device_spec _ _ _).1
    (device_spec _ _ _).2 (device_spec _ _ _).2

abbrev E := Fin 2 → ℝ
def f (x : E) := state (x 0) 0
def A : E →L[ℝ] Mat Devices.Bit :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (D 0)
def e : E := ![1,0]

theorem surface : Surface (S 0) f A := by
  refine ⟨traceFree 0, fun _ => physical _ 0, ?_⟩
  intro v
  have hd := (hasDerivAt_id' (0:ℝ)).mul_const (v 0)
  have ht : HasDerivAt (fun t : ℝ => state t 0) (D 0) (0 * v 0) := by
    rw [zero_mul]
    exact tangent 0
  have hx := ht.scomp (0:ℝ) hd
  rw [one_mul] at hx
  exact hx

theorem design_gain : 499/250 ≤ best L (two (S 0) f A e) := by
  have h := (greatest schedules (two (S 0) f A e)).2 ⟨[2],by simp [Reuse.L],rfl⟩
  simp only [Declared.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  apply le_trans _ h
  change 499/250 ≤ design (S 0) (state 0 0) ((1:ℝ) • D 0) 2
  rw [one_smul,design]
  apply le_trans _ (le_max_left _ _)
  exact le_trans (show 499/250 ≤ ((2:ℕ):ℝ) * (499/500) by norm_num)
    (mul_le_mul_of_nonneg_left unit_information (by norm_num))

theorem local_gain :
    ∃ l ∈ L, ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → E → ℝ),
      Precision.Run (Meter (S 0) f) l p ∧ Laboratory (S 0) f L p ∧
      499/250 ≤ earned p e ∧ optimum (S 0) f L e / 10 ≤ earned p e := by
  obtain ⟨l,hl,Ω,_,p,hr,hp,_,ratio,gain,_⟩ := surface.reset_ten schedules e
  exact ⟨l,hl,Ω,_,p,hr,hp,design_gain.trans gain,ratio.trans gain⟩

#print axioms center
#print axioms difference
#print axioms moments
#print axioms effect_mass
#print axioms normalization
#print axioms legal_report
#print axioms trial
#print axioms cap_witness
#print axioms live_report
#print axioms physical_gain
#print axioms reset_gain
#print axioms surface
#print axioms design_gain
#print axioms local_gain

end QuantumLearning.PaperWitness.ResetTest
