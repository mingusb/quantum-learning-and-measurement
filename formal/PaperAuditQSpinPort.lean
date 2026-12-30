import GuardedPhaseSharp

/-! # A spin experiment with a fixed visibility

I take the eigenvectors of Pauli Y proportional to (1,i) and (i,1).
With these phases X interchanges them. Each Choi index is (output,input).
The two vector normalizations and the scaled Choi convention contribute
a factor of one eighth at each site.
-/

open Matrix Phase QuantumLearning.GuardedPhase QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

def sign (x : Bool) : ℝ := if x then -1 else 1

def wave (x : Bool) : Q → ℂ :=
  if x then ![Complex.I,1] else ![1,Complex.I]

def arm (x y : Bool) (w : Wire) := wave y w.1 * conj (wave x w.2)

def pair (x z y : Bool) : Mat Wire :=
  (1/8 : ℝ) • vecMulVec (arm x y) (star (arm z y))

def kernel (v : ℝ) (x y : Bool) : ℝ := (1 + sign x * sign y * v)/2

theorem completeness (x z : Bool) :
    ∑ y, pair x z y =
      carry Q ((1/4 : ℝ) • vecMulVec (star (wave x)) (wave z)) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [pair,arm,wave,carry,vecMulVec,
      Matrix.kroneckerMap_apply] <;> ring

theorem normalized_pair {X : Mat Wire} (h : proc channelSpace X) (x z : Bool) :
    ∑ y, (pair x z y * X).trace = if x = z then 1 else 0 := by
  have ht := h.2
  change traceOut (X - 1) = 0 at ht
  rw [foldSub,sub_eq_zero,traceOut_one] at ht
  rw [← trace_sum,← Matrix.sum_mul,completeness,trace_carry_mul,ht]
  cases x <;> cases z <;> apply Complex.ext <;>
    simp [wave,vecMulVec,trace,Q,Fin.sum_univ_two] <;> norm_num

theorem reduce_pair (M : Mat Q) (x z y : Bool) :
    (pair x z y * scaled M).trace =
      ∑ i : Q, ∑ j : Q,
        (arm x y (i,i) * conj (arm z y (j,j)) * M j i) / 4 := by
  simp [trace,Matrix.mul_apply,Fintype.sum_prod_type,pair,GuardedPhase.scaled,GuardedPhase.embed,
    vecMulVec,Complex.real_smul]
  ring

theorem nominal_pair (v : ℝ) (x z y : Bool) :
    (pair x z y * channel v).trace = if x = z then (kernel v x y : ℂ) else 0 := by
  rw [channel,reduce_pair]
  cases x <;> cases z <;> cases y <;> apply Complex.ext <;>
    simp [Q,Fin.sum_univ_two,arm,wave,GuardedPhase.correlation,kernel,sign] <;> ring

theorem derivative_pair (v : ℝ) (x z y : Bool) :
    (pair x z y * phaseDerivative v).trace =
      if x = z then 0 else ((sign y*v/2:ℝ) : ℂ) := by
  rw [phaseDerivative,reduce_pair]
  cases x <;> cases z <;> cases y <;> apply Complex.ext <;>
    simp [Q,Fin.sum_univ_two,arm,wave,GuardedPhase.direction,sign] <;> ring

#print axioms completeness
#print axioms normalized_pair
#print axioms reduce_pair
#print axioms nominal_pair
#print axioms derivative_pair

end QuantumLearning.PaperAuditQ.Spin
