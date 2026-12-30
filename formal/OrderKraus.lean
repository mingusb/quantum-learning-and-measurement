import OrderMinimum

/-!
# Diagonal Kraus realizations of the three physical channels
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000


abbrev PathAmp := Bit → ℂ
def Represents {n : Type} [Fintype n] (A : n → PathAmp) (x : ℂ) : Prop :=
  ∀ i j, (∑ a, A a i * conj (A a j)) = qubit x i j

theorem phase_noise {x : ℂ} (h : ‖x‖ ≤ 1) :
    ∃ A : Bit → PathAmp, Represents A x := by
  let r : ℂ := ↑(Real.sqrt (1 - ‖x‖ ^ 2))
  have p : 0 ≤ 1 - ‖x‖ ^ 2 := sub_nonneg.mpr (by
    nlinarith only [norm_nonneg x,h])
  have e : x * conj x + r * conj r = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm]
    dsimp [r]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt p, ← Complex.ofReal_add]
    simp
  refine ⟨![![1,x],![0,r]],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,qubit,e]

def gates (x y z : PathAmp) (i : Ix) : ℂ :=
  x (high i) * y (mid i) * z (low i)

def channels {l m n : Type} (A : l → PathAmp) (B : m → PathAmp) (C : n → PathAmp)
    (k : l × m × n) := gates (A k.1) (B k.2.1) (C k.2.2)

theorem gate_mixture {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
    {A : l → PathAmp} {B : m → PathAmp} {C : n → PathAmp}
    {x y z : ℂ} (h : Represents A x) (p : Represents B y) (q : Represents C z)
    (i j : Ix) :
    ∑ k, channels A B C k i * conj (channels A B C k j) = state3 x y z i j := by
  unfold Represents at h p q
  rw [state3, Matrix.of_apply, mul_comm _ (qubit z _ _), mul_comm (qubit x _ _)]
  simp only [← h,← p,← q,Fintype.sum_prod_type,gates,
    channels,map_mul, Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.phase_noise
#print axioms Phase.ThreeCalls.gate_mixture

