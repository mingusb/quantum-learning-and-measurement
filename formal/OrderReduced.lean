import OrderSymmetries

/-!
# Effect-wise preservation of the full law and reduction of all three totals
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {Ω : Type} [Fintype Ω] {E : Ω → CM}

theorem sum_joint (E : Ω → CM) :
    ∑ i, jointAvg (E i) = jointAvg (∑ i, E i) := by
  ext i j
  simp only [jointAvg,orbit,rotate,mirror,reflect,Matrix.sum_apply,Matrix.add_apply,
    Matrix.smul_apply, Matrix.submatrix_apply,Matrix.transpose_apply,
    Finset.smul_sum,← Finset.sum_add_distrib]

theorem sum_last (E : Ω → CM) :
    ∑ i, lastAvg (E i) = lastAvg (∑ i, E i) := by
  ext i j
  simp only [lastAvg,exchange,mirror,reflect,Matrix.sum_apply,Matrix.add_apply,
    Matrix.smul_apply, Matrix.submatrix_apply,Matrix.transpose_apply,
    Finset.smul_sum,← Finset.sum_add_distrib]

def Simulates (E D : Ω → CM) := ∀ i (z : ℂ), eval3 (D i) z z z = eval3 (E i) z z z

def Realizes (E : Ω → CM) (S : Set CM) := (∀ i, (E i).PosSemidef) ∧ (∑ i, E i) ∈ S

theorem reduces_joint (h : ∀ i, (E i).PosSemidef) (n : Normal (∑ i, E i)) :
    ∃ D, Simulates E D ∧ Realizes D jointSet := by
  refine ⟨fun i => jointAvg (E i),?_,fun i => joint_psd (h i),?_⟩
  · intro i z
    rw [eval_joint]
    ring
  · rw [sum_joint]
    exact full_member (joint_psd (Matrix.posSemidef_sum _ (fun i _ => h i)))
      (normal_joint n) (joint_reflects _) (joint_cyclic _)

theorem reduces_parallel (h : ∀ i, (E i).PosSemidef) (n : Normal (∑ i, E i))
    (d : Diag (∑ i, E i)) : ∃ D, Simulates E D ∧ Realizes D parSet := by
  refine ⟨fun i => jointAvg (E i),?_,fun i => joint_psd (h i),?_⟩
  · intro i z
    rw [eval_joint]
    ring
  · rw [sum_joint]
    exact par_plate (joint_psd (Matrix.posSemidef_sum _ (fun i _ => h i)))
      (normal_joint n) (joint_reflects _) (joint_cyclic _) (diagonal_preserved d)

theorem reduces_fixed (h : ∀ i, (E i).PosSemidef) (n : Normal (∑ i, E i))
    (l : Last (∑ i, E i)) : ∃ D, Simulates E D ∧ Realizes D fixSet := by
  refine ⟨fun i => lastAvg (E i),?_,fun i => last_psd (h i),?_⟩
  · intro i z
    rw [eval_last]
    ring
  · rw [sum_last]
    exact last_member (last_psd (Matrix.posSemidef_sum _ (fun i _ => h i)))
      (normal_last n) (last_reflects _) (last_exchanged _) (last_preserved l)

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.sum_joint
#print axioms Phase.ThreeCalls.sum_last
#print axioms Phase.ThreeCalls.reduces_joint
#print axioms Phase.ThreeCalls.reduces_parallel
#print axioms Phase.ThreeCalls.reduces_fixed

