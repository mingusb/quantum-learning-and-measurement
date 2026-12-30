import ReceiverSkySaturated

/-!
# Every allowed pulse train defines a bounded real linear phase
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

variable {ι : Type*} [Fintype ι] {u : ι → ℂ}

def pulseForm (u : ι → ℂ) : Tape ι →ₗ[ℝ] ℝ where
  toFun := phase_sum u
  map_add' x y := by
    simp only [phase_sum,PiLp.add_apply,quadrupole,projection,mul_add,Complex.add_re,
      Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [phase_sum,PiLp.smul_apply,quadrupole,projection,mul_smul_comm,
      RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.reLm.map_smul r _

def trainPhase (hu : ∀ i, ‖u i‖ ≤ 1) : Phase (Tape ι) where
  eval := pulseForm u
  bound x := by
    rw [PiLp.norm_eq_of_L1]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    simpa only [quadrupole,projection,mul_zero,Complex.zero_re,sub_zero]
      using size_limit (hu i) (x i) 0

theorem identical_law (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool) (x : Tape ι) :
    (tide_reading hu M).law x = (coherent (trainPhase hu) M).law x := by
  rw [Family.at_phase]
  rfl

theorem identical_tests (A B : Set (Tape ι)) (N : Submodule ℝ (Tape ι)) (p : ℝ) :
    (∃ (u : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
       familyGuarantee A B N (tide_reading hu M) p) ↔
     ∃ (L : Phase (Tape ι)) (M : Readout Bool), familyGuarantee A B N (coherent L M) p := by
  constructor
  · rintro ⟨u,hu,M,h⟩
    exact ⟨trainPhase hu,M,by simpa only [familyGuarantee,identical_law] using h⟩
  · rintro ⟨L,M,h⟩
    obtain ⟨u,hu,he⟩ := decompose_phase L
    exact ⟨u,hu,M,by simpa only [familyGuarantee,Family.at_phase,coherent_law,he] using h⟩

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.identical_law
#print axioms QuantumLearning.Receiver.Decision.Sky.identical_tests
