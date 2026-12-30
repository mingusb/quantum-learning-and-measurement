import ResetBridgeNoiseDesign
import StopBridgeChain

/-!
# Observable probability laws with a single final readout
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open StopBridge

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ} {L : ℕ}


def run (v : ℝ) (Z : Fin m → Mat Wire) (E : Ω → Mat Q) (y : Ω) :=
  finalLaw (uniform m v) (uniform m 1) Z (E y)

def Experiment (v : ℝ) (m : ℕ) (P : Ω → ℝ → ℝ) : Prop :=
  ∃ (Z : Fin m → Mat Wire) (E : Ω → Mat Q),
    (∀ i, cross channelSpace (Z i)) ∧ POVM E ∧ P = run v Z E

omit [Fintype Ω] in
lemma observe_one (P : Ω → ℝ → ℝ) : observe 1 P = P := by
  funext i t
  simp [observe,StopBridge.line]

lemma smooth_of_law (h : Law P) : Smooth P := by
  simpa only [observe_one] using h.smooth 1

omit [Fintype Ω] in
lemma smooth_direction (h : Smooth P) (w : ℝ) : Smooth (observe w P) := by
  refine ⟨fun i t => h.nonneg i (t*w),?_⟩
  intro i
  have hd : DifferentiableAt ℝ (P i) ((0:ℝ)*w) := by simpa using h.diff i
  exact hd.comp (f:=fun t : ℝ => t*w) 0 (differentiableAt_id.mul_const w)

theorem raw_smooth (hv : Visible v) {Z : Fin m → Mat Wire}
    (hz : ∀ i, cross channelSpace (Z i)) {E : Ω → Mat Q} (he : POVM E) :
    Smooth (run v Z E) := by
  constructor
  · intro i t
    refine rp_nonneg (he.positive i) (state_psd ?_)
    apply Fringe.prod_norm_le
    exact fun j => (hz j).disk (hv.trial t)
  · intro i
    exact (finalLaw_derivative _ _ _ (he.positive i).isHermitian).differentiableAt

theorem Experiment.law (h : Experiment v m P) (hv : Visible v) : Law P := by
  obtain ⟨Z,E,hz,he,rfl⟩ := h
  refine ⟨smooth_direction (raw_smooth hv hz he),?_⟩
  intro t
  let z := ∏ i, (trajectory (uniform m v) (uniform m 1) t i * Z i).trace
  rw [← state_one z,rp_comm,← he.total,rp_sum]
  exact Finset.sum_congr rfl fun _ _ => rp_comm _ _

theorem raw_information (hv : Visible v) {Z : Fin m → Mat Wire}
    (hz : ∀ i, cross channelSpace (Z i)) {E : Ω → Mat Q} (he : POVM E) :
    StopFilter.information (run v Z E) = protectedInfo (uniform m v) (uniform m 1) Z E := by
  rw [(raw_smooth hv hz he).information]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [run,(finalLaw_derivative _ _ _ (he.positive i).isHermitian).deriv,finalLaw_zero]

theorem Experiment.upper (h : Experiment v m P) (hv : Visible v) :
    StopFilter.information P ≤ I m v := by
  obtain ⟨Z,E,hz,he,rfl⟩ := h
  rw [raw_information hv hz he]
  exact hv.upper hz he.positive he.total

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Experiment.law
#print axioms QuantumLearning.GuardedPhase.Visibility.Experiment.upper
