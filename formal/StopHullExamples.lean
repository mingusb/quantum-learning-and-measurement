import StopHullPacked

/-! The three-duration example with exact rational continuation values.
The computed atoms attain the optimum over all real distributions. -/

namespace QuantumLearning.StopHull

def exA : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4

def exB : ℕ → ℚ
  | 1 => 22
  | 2 => 37/2
  | _ => 11/2

theorem sample : pack exA exB 3 =
    (905/37,[(3,196/1369),(2,480/1369),(1,693/1369)]) := by
  decide +kernel

theorem sample_optimal : Optimal 3 (embed exA) (embed exB) (↑(905/37 : ℚ))
    (fun i => ↑(lookup i ([(3,196/1369),(2,480/1369),(1,693/1369)] : Atoms ℚ))) := by
  have ha : Monotone exA := by
    apply monotone_nat_of_le_succ
    rintro (_|_|_|i) <;> norm_num [exA]
  have h := (sparse_bellman (A := exA) rfl ha exB (show 0 < 3 by decide)).2.2
  rw [sample] at h
  exact h

#print axioms sample
#print axioms sample_optimal

end QuantumLearning.StopHull
