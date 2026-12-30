import StopBridgePlanBind
open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}

open Qubit
namespace Rotation
variable {r s u z : ℝ}


def orth := (1 : Mat Bool) - start

def ray (x y : ℝ) := x^2 • start + y^2 • orth + (2*x*y) • Qubit.tangent

theorem ray_seed : ray 1 0 = start := by simp [ray]

theorem apply_ray (K : Mat Bool) (x y : ℝ) :
    Qubit.filter K (ray x y) = x^2 • Qubit.filter K start + y^2 • Qubit.filter K orth +
      (2*x*y) • Qubit.filter K tangent := by
  simp only [Qubit.filter,ray,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem keep_orth (r : ℝ) : Qubit.filter (keep r) orth = orth := by
  have ha : start * orth = 0 := by rw [orth,Matrix.mul_sub,mul_one,start_sq,sub_self]
  have hb : orth * start = 0 := by rw [orth,Matrix.sub_mul,one_mul,start_sq,sub_self]
  rw [Qubit.filter,keep_herm]
  simp only [keep,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,ha,hb,smul_zero,one_mul,mul_one,add_zero]

theorem stop_orth (s : ℝ) : Qubit.filter (stop s) orth = 0 := by
  have ha : start * orth = 0 := by rw [orth,Matrix.mul_sub,mul_one,start_sq,sub_self]
  simp only [Qubit.filter,stop,Matrix.smul_mul,ha,smul_zero,zero_mul]

theorem continue_ray (r x y : ℝ) : Qubit.filter (keep r) (ray x y) = ray (r*x) y := by
  rw [apply_ray,keep_start,keep_orth,keep_tangent,ray]
  module

theorem stop_ray (s x y : ℝ) : Qubit.filter (stop s) (ray x y) = ray (s*x) 0 := by
  rw [apply_ray,stop_start,stop_orth,stop_tangent,ray]
  module

theorem ray_trace (x y : ℝ) : (ray x y).trace.re = x^2+y^2 := by
  norm_num [ray,orth,trace_smul,start_trace,tangent_trace,trace_one,Complex.smul_re]
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]

theorem sign_orth (b : Bool) : rp (Qubit.sign b) orth = 1/2 := by
  have hs := sign_start b
  have ht : (Qubit.sign b).trace.re = 1 := by
    norm_num [Qubit.sign,trace_add,trace_smul,tangent_trace,trace_one,Complex.real_smul]
  rw [rp,orth,Matrix.mul_sub,mul_one,trace_sub,Complex.sub_re,ht,← rp,hs]
  norm_num

theorem sign_ray (b : Bool) (x y : ℝ) :
    rp (Qubit.sign b) (ray x y) = (x^2+y^2+StopFilter.sign b*(2*x*y))/2 := by
  simp only [rp,ray,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,
    Complex.smul_re,smul_eq_mul]
  rw [← rp,sign_start,← rp,sign_orth,← rp,sign_tangent]
  ring

theorem ray_entry (x y : ℝ) (i j : Bool) :
    ray x y i j = if i = j then ((x : ℂ)^2+(y : ℂ)^2)/2
      else ((x : ℂ) + (if i then Complex.I else -Complex.I) * y)^2 / 2 := by
  cases i <;> cases j <;>
    simp [ray,orth,start,Qubit.tangent,Complex.real_smul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

#print axioms continue_ray
#print axioms stop_ray
#print axioms sign_ray
#print axioms ray_entry
end Rotation
end QuantumLearning.StopBridge.Circle
