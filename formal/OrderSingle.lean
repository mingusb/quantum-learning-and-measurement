import OrderShort

/-!
# A single dephasing call and an empty experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

variable {Ω : Type} [Fintype Ω]

theorem one_call (E : Ω → Mat Bit) (p : ∀ y, (E y).PosSemidef)
    (n : ∀ z : ℂ, ‖z‖ ≤ 1 → ((∑ y, E y)*qubit z).trace = 1) :
    ∃ (v : Bit → ℂ) (M : Ω → Mat Bit), Prepared v ∧ Observable M ∧
      ∀ y (z : ℂ), (M y * (diagonal v * qubit z * (diagonal v)ᴴ)).trace =
        (E y * qubit z).trace := by
  let F := ∑ y, E y
  let L : Wire →ₗ[ℂ] ℂ :=
    { toFun := fun u => (F 0 0 + F 1 1)*u 0 + F 0 1*u 1 + F 1 0*u 2
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring }
  have h (z : ℂ) (hz : ‖z‖ ≤ 1) : L (phase z) = 1 := by
    rw [← n z hz]
    simp [L,phase,qubit,F,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have h₀ := coefficient L 1 h 0
  have h₁ := coefficient L 1 h 1
  have h₂ := coefficient L 1 h 2
  simp [L,pick,offset] at h₀ h₁ h₂
  have ht : F.trace = 1 := by simpa [Matrix.trace,Fin.sum_univ_two] using h₀
  have hd : ∀ i j, i ≠ j → F i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact (hij rfl).elim
  obtain ⟨v,M,hv,hM,he⟩ := diagonal_readout p ht hd
  exact ⟨v,M,hv,hM,fun y z => he y _⟩

theorem no_calls (E : Ω → Mat Unit) (p : ∀ y, (E y).PosSemidef)
    (n : (∑ y, E y).trace = 1) : Observable E := by
  refine ⟨p,?_⟩
  ext i j
  cases i
  cases j
  simpa [Matrix.trace] using n

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.one_call
#print axioms Phase.ThreeCalls.no_calls

