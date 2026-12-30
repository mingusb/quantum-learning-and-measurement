import PaperAuditPooledCompare

/-!
# Rational parameters for adaptive redistribution of the call budget
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

def low : ℕ → ℝ
  | 0 => 0.9898705
  | 1 => 0.9923975
  | 2 => 0.9926877
  | 3 => 0.9949486
  | _ => 1

def high : ℕ → ℝ
  | 0 => 100
  | 1 => 1.0026098
  | 2 => 1.0025073
  | 3 => 1.0017169
  | _ => 1

def clean : ℝ := 0.9949486
def discount : ℝ := 0.9949485
def rate : ℝ := 0.9999475
def score : ℝ := 0.65
def fault : ℝ := 0.000005

lemma stage (k : ℕ) : 0.9898 ≤ low k ∧ low k ≤ 1 ∧ 1 ≤ high k ∧ high (k+1) ≤ 1.003 := by
  match k with
  | 0 | 1 | 2 | 3 | _+4 => norm_num [low,high]

lemma tail (k : ℕ) (hk : 4 ≤ k) : low k = 1 ∧ high k = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  exact ⟨rfl,rfl⟩

theorem query_check (k : ℕ) :
    Check (a^2) (high k-low k) (high k-clean*high (k+1)) (clean*(high (k+1)-low (k+1))) := by
  match k with
  | 0 | 1 | 2 | 3 | _+4 => norm_num [Check,low,high,clean,a]

theorem read_check (k : ℕ) (hk : k < 4) :
    Check (1/4) (high k-low k) (high k-score) (score-1) := by
  interval_cases k <;> norm_num [Check,low,high,score]

theorem charge_check :
    (1-fault)/clean + fault*(1.003/0.9898) ≤ 1/discount ∧
    low 0 ≤ rate*discount^2 := by
  norm_num [fault,clean,discount,rate,low]

#print axioms stage
#print axioms query_check
#print axioms read_check
#print axioms charge_check
end QuantumLearning.GateTetra.Pooled
