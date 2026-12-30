import StopBridgeArcPolynomial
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

def AtMost (f : ℂ → ℂ) (n : ℕ) :=
  ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ f = fun z => P.eval z

theorem AtMost.inside (h : AtMost f n) : Integrated.inside f := by
  obtain ⟨P,_,rfl⟩ := h
  exact poly_inside P

theorem AtMost.penalty (h : AtMost f n) (hn : f 1 ≠ 0)
    (ha : 0 ≤ a) (hb : b ≤ 2*π) (hab : a < b) (hp : b-a ≤ π) :
    Arc.penalty a b f ≤ (b-a) * scale (b-a) * n := by
  obtain ⟨P,hP,rfl⟩ := h
  exact polynomial hn hP ha hb hab hp

theorem AtMost.sum {G : Y → ℂ → ℂ} (h : ∀ y, AtMost (G y) n) (c : Y → ℂ) :
    AtMost (fun z => ∑ y, c y * G y z) n := by
  choose P hP he using h
  refine ⟨∑ y, C (c y) * P y,natDegree_sum_le_of_forall_le _ _ ?_,?_⟩
  · exact fun y _ => (natDegree_C_mul_le _ _).trans (hP y)
  · simp only [eval_finsetSum,eval_mul,eval_C,he]

omit [Fintype D] in
theorem count (i : D) (v : Fin n → D) : (∑ j, shift i (v j)) ≤ n := by
  calc
    _ ≤ ∑ _j : Fin n, 1 := sum_le_sum fun j _ => by unfold shift;split <;> norm_num
    _ = _ := by simp

theorem path (h : pathModel F N) (i : D) (y : Y) :
    AtMost (fun z => F (gate (shift i) z) y) (N y) := by
  obtain ⟨_,Ω,hΩ,c,w,he⟩ := h
  let _ := hΩ
  refine ⟨∑ s, C (c y s) * Polynomial.X ^ (∑ j, shift i (w y s j)),
    natDegree_sum_le_of_forall_le _ _ ?_,?_⟩
  · exact fun s _ => (natDegree_C_mul_X_pow_le _ _).trans (count _ _)
  · funext z
    simp only [gate,he,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.prod_pow_eq_pow_sum]

#print axioms AtMost.penalty
#print axioms AtMost.sum
#print axioms path
end Arc
end Phase.Certification.Integrated
