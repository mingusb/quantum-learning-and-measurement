import PaperAuditPooledLaboratory

/-!
# The pooled guarantee for a prepared laboratory with no prior information
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q : ℕ} {p : Law n}
def fresh (n : ℕ) : State n Unit := Matrix.of fun _ _ => (1/2:ℂ)^n

theorem blank (n : ℕ) : gram (fresh n) = start n := by
  ext x y
  rw [start_entry,gram,Matrix.mul_apply]
  simp only [conjTranspose_apply,fresh,of_apply,Complex.star_def,map_pow,map_div₀,map_one,
    map_ofNat,← mul_pow]
  simp
  norm_num
  rw [one_div,inv_pow]

def Run (q : ℕ) (p : Law n) : Prop := Laboratory n Unit q (fresh n) p

theorem from_lab (h : Run q p) : Tree n q (start n) p := by
  rw [← blank]
  exact recorded h

theorem unrestricted (h : Run q p) (m : ℕ) :
    discount^q * (score^m * within p m) ≤ low 0 ^ n := pooled (from_lab h) m

theorem accuracy (h : Run q p) (hq : q ≤ 2*n) :
    within p (n/10000) ≤ (0.9101:ℝ)^(n/10000) :=
  shared (from_lab h) hq (Nat.mul_div_le _ _)

theorem finite_lab {p : Law 1000000} (h : Run q p) :
    (q ≤ 2000000 → within p 100 < 1/12000) ∧
    (q ≤ 2001000 → within p 100 < 1/75) :=
  million_devices (from_lab h)

#print axioms blank
#print axioms from_lab
#print axioms unrestricted
#print axioms accuracy
#print axioms finite_lab
end QuantumLearning.GateTetra.Pooled
