import WordSpectralCenter
import UnitaryPureSpace

/-!
# Turning a label distribution into a coherent parallel input
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory Real
variable {d n : Type} [Fintype n] [Fintype d]
  {Q T U V : Mat n} {p : d → ℝ} {x : d → n}

def preparation (Q : Mat n) (p : d → ℝ) (x : d → n) : Matrix n d ℂ :=
  Matrix.of fun i k => (√(p k) : ℂ) * Q i (x k)

theorem expectation (hp : ∀ k, 0 ≤ p k) :
    ((preparation Q p x)ᴴ * (T * preparation Q p x)).trace =
      ∑ k, (p k : ℂ) * (Qᴴ * T * Q) (x k) (x k) := by
  rw [Matrix.mul_assoc Qᴴ]
  apply Finset.sum_congr rfl
  intro k _
  rw [diag_apply,Matrix.mul_apply,Matrix.mul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [preparation,conjTranspose_apply,of_apply,star_mul,Complex.star_def,
    Complex.conj_ofReal,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : ((√(p k) : ℂ))^2 = (p k : ℂ) := by
    exact_mod_cast Real.sq_sqrt (hp k)
  calc
    _ = ((√(p k) : ℂ))^2 * (conj (Q i (x k)) * (T i j * Q j (x k))) := by ring
    _ = _ := by rw [he]

theorem preparation_trace [DecidableEq n] (hq : Qᴴ * Q = 1) (hp : ∀ k, 0 ≤ p k)
    (ho : ∑ k, p k = 1) : (preparation Q p x * (preparation Q p x)ᴴ).trace = 1 := by
  have h := expectation (Q:=Q) (x:=x) (T:=1) hp
  simp only [Matrix.one_mul,hq,Matrix.one_apply_eq,mul_one,
    ← Complex.ofReal_sum,ho,Complex.ofReal_one] at h
  rwa [trace_mul_comm]

theorem sensor_inner (hp : ∀ k, 0 ≤ p k) :
    ⟪pureKet (preparation Q p x) U,pureKet (preparation Q p x) V⟫_ℂ =
      ∑ k, (p k : ℂ) * (Qᴴ * (Uᴴ * V) * Q) (x k) (x k) := by
  rw [pureKet,pureKet,pureVec_inner,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ,expectation hp]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.expectation
#print axioms QuantumLearning.WordSpectral.preparation_trace
#print axioms QuantumLearning.WordSpectral.sensor_inner

