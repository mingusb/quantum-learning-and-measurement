import LearnBridgeDiagonalSignal

/-!
# All four contributions to the Gaussian exponent on a prescribed contour
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual
variable {x y : H} {u v : Path ι} {α : Type} [Fintype α]
variable (P : Spectrum ι M) (u v : Path ι)

def piece (a b : Bool) (z : Domain) :=
  ∑ i, ∑ j, ((R.strength i * R.strength j : ℝ) : ℂ) *
    integrand P (a,i) (b,j) (u.monomial v) [] z

theorem left_left (z : Domain) : R.piece P u v false false z =
    -conj (u.overlap u P R.strength z) := by
  rw [← u.overlap_swap,u.overlap_sum,piece,sum_comm]
  simp only [← sum_neg_distrib,integrand,pair,addPair,atTime,Path.monomial,
    List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,Path.sign,
    Bool.false_eq_true,↓reduceIte,Complex.ofReal_mul,Prod.fst_swap,Prod.snd_swap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring_nf
  simp [Complex.I_sq]

theorem left_right (z : Domain) : R.piece P u v false true z =
    u.overlap v P R.strength z := by
  rw [u.overlap_sum,piece]
  simp only [integrand,pair,addPair,atTime,Path.monomial,
    List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,Path.sign,
    ↓reduceIte,Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring_nf
  simp [Complex.I_sq]

theorem right_left (z : Domain) : R.piece P u v true false z =
    conj (v.overlap u P R.strength z) := by
  rw [← u.overlap_swap,u.overlap_sum,piece,sum_comm]
  simp only [integrand,pair,addPair,atTime,Path.monomial,
    List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,Path.sign,
    Bool.false_eq_true,↓reduceIte,Complex.ofReal_mul,Prod.fst_swap,Prod.snd_swap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring_nf
  simp [Complex.I_sq]

theorem right_right (z : Domain) : R.piece P u v true true z =
    -v.overlap v P R.strength z := by
  rw [v.overlap_sum,piece]
  simp only [← sum_neg_distrib,integrand,pair,addPair,atTime,Path.monomial,
    List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,Path.sign,
    ↓reduceIte,Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring_nf
  simp [Complex.I_sq]

#print axioms left_left
#print axioms left_right
#print axioms right_left
#print axioms right_right

end Receiver
end Wick
end QuantumLearning.Stationary
