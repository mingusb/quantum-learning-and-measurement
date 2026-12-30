import ReceiverDecisionQuadrupole

/-!
# Realizing the optimizing phase with a sequence of bounded pair separations
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι]

abbrev Tape (ι : Type*) := PiLp 1 (fun _ : ι => ℂ)

def slot [DecidableEq ι] (i : ι) : ℂ →ₗ[ℝ] Tape ι where
  toFun z := PiLp.single 1 i z
  map_add' _ _ := PiLp.single_add 1 _
  map_smul' r z := by
    apply PiLp.ext
    intro j
    rw [PiLp.smul_apply,PiLp.single_apply,PiLp.single_apply,RingHom.id_apply]
    split <;> simp

theorem unpack [DecidableEq ι] (x : Tape ι) : ∑ i, slot i (x i) = x := by
  apply PiLp.ext
  intro j
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  change (∑ i, (PiLp.single 1 i (x i) : Tape ι) j) = x j
  simp [PiLp.single_apply]

def phase_sum (u : ι → ℂ) (x : Tape ι) := ∑ i, quadrupole (u i) (x i)

theorem decompose_phase (L : Phase (Tape ι)) :
    ∃ u : ι → ℂ, (∀ i, ‖u i‖ ≤ 1) ∧ ∀ x, L.eval x = phase_sum u x := by
  classical
  have h (i : ι) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ t, L.eval (slot i t) = quadrupole z t := by
    apply finite_control (L.eval.comp (slot i))
    intro z
    exact (L.bound (slot i z)).trans_eq (PiLp.norm_single 1 (fun _ : ι => ℂ) i z)
  choose u hu he using h
  refine ⟨u,hu,fun x => ?_⟩
  conv_lhs => rw [← unpack x,map_sum]
  simp only [he,phase_sum]

theorem quadrupole_train {u : ι → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) :
    Run (Tape ι) Qubit (fun x => rotated (phase_sum u x)) (fun x y => ‖x-y‖) := by
  refine Run.relax (fun x y => ?_)
    (train (fun i (x : Tape ι) => quadrupole (u i) (x i)) Finset.univ)
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_le_sum (fun i _ => size_limit (hu i) (x i) (y i))

end QuantumLearning.Receiver.Decision

#print axioms QuantumLearning.Receiver.Decision.unpack
#print axioms QuantumLearning.Receiver.Decision.decompose_phase
#print axioms QuantumLearning.Receiver.Decision.quadrupole_train

