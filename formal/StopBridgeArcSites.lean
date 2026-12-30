import StopBridgeArcFactorial
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}
open Polynomial
variable {P : Polynomial ℂ}
variable {i j : ℕ} {ρ : ℝ}

def theta (a α : ℝ) (n i : ℕ) := a + (α / n)*i

def site (a α : ℝ) (n i : ℕ) := circle (theta a α n i)

theorem theta_mem (ha : 0 < α) (hn : 0 < n) (hi : i ≤ n) :
    theta a α n i ∈ Set.Icc a (a+α) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [theta]
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_right ?_ a⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hn']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) ha.le

theorem theta_dist (a : ℝ) (ha : 0 < α) (hn : 0 < n) (i j : ℕ) :
    |theta a α n i - theta a α n j| = α/n * |(i:ℝ)-j| := by
  rw [theta,theta,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (div_pos ha (Nat.cast_pos.mpr hn))]

theorem spacing (a : ℝ) (ha : 0 < α) (hp : α ≤ π) (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    2 * α / (π*n) * |(i:ℝ)-j| ≤ ‖site a α n i - site a α n j‖ := by
  have hi' := theta_mem (a:=a) ha hn hi
  have hj' := theta_mem (a:=a) ha hn hj
  have he : |theta a α n i - theta a α n j| ≤ π :=
    abs_sub_le_iff.mpr (by constructor <;> linarith [hi'.1,hi'.2,hj'.1,hj'.2])
  have h := distance he
  rw [theta_dist a ha hn] at h
  refine le_trans (le_of_eq ?_) h
  ring

theorem separated (a : ℝ) (ha : 0 < α) (hp : α ≤ π) (hn : 0 < n) :
    Set.InjOn (site a α n) (range (n+1) : Set ℕ) := by
  intro i hi j hj he
  by_contra h
  have hh : (i:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hd := spacing a ha hp hn (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [he,sub_self,norm_zero] at hd
  exact not_lt_of_ge hd (mul_pos (by positivity) (abs_pos.mpr hh))

#print axioms theta_mem
#print axioms spacing
#print axioms separated
end Arc
end Phase.Certification.Integrated
