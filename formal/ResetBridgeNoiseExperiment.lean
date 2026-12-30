import ResetBridgeNoiseLaw

/-!
# Readout laws for arbitrary deadlines and basis-state probes
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

open StopBridge

variable {Ω : Type} [Fintype Ω] {P : Ω → ℝ → ℝ} {L : ℕ}


def Basis (v : ℝ) (m : ℕ) (P : Bool → ℝ → ℝ) : Prop :=
  ∃ E : Bool → Mat Q, POVM E ∧ P = run v (fun _ : Fin m => basis) E

theorem Basis.experiment {P : Bool → ℝ → ℝ} (h : Basis v m P) : Experiment v m P := by
  obtain ⟨E,he,rfl⟩ := h
  exact ⟨_,_,fun _ => (basis_arm v).valid,he,rfl⟩

theorem Arm.experiment (hv : Visible v) {Z : Mat Wire} {c d : ℝ} (h : Arm v Z c d)
    (m : ℕ) :
    ∃ E : Bool → Mat Q, POVM E ∧
      StopFilter.information (run v (fun _ : Fin m => Z) E) = reward m c d ∧
      ∀ b, run v (fun _ : Fin m => Z) E b 0 = 1/2 := by
  obtain ⟨E,he,ht,hb,hi⟩ := h.sign m
  refine ⟨E,⟨he,ht⟩,?_,?_⟩
  · exact (raw_information hv (fun _ => h.valid) ⟨he,ht⟩).trans hi
  · intro b
    rw [run,finalLaw_zero,hb]

theorem Visible.bit (hv : Visible v) (m : ℕ) :
    ∃ P : Bool → ℝ → ℝ, Experiment v m P ∧ StopFilter.information P = I m v ∧
      ∀ b, P b 0 = 1/2 := by
  obtain ⟨Z,c,d,hz,he⟩ := hv.plan m
  obtain ⟨E,hE,hq,hh⟩ := hz.experiment hv m
  exact ⟨_,⟨_,E,fun _ => hz.valid,hE,rfl⟩,hq.trans he,hh⟩

theorem Visible.ordinary (hv : Visible v) (m : ℕ) :
    ∃ P : Bool → ℝ → ℝ, Basis v m P ∧ StopFilter.information P = reward m v v ∧
      ∀ b, P b 0 = 1/2 := by
  obtain ⟨E,hE,hq,hh⟩ := (basis_arm v).experiment hv m
  exact ⟨_,⟨E,hE,rfl⟩,hq,hh⟩

theorem Visible.experimental_maximum (hv : Visible v) (m : ℕ) :
    IsGreatest {a : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Experiment v m P ∧ StopFilter.information P = a} (I m v) := by
  constructor
  · obtain ⟨P,hp,hi,_⟩ := hv.bit m
    exact ⟨Bool,inferInstance,P,hp,hi⟩
  · rintro _ ⟨_,_,_,hp,rfl⟩
    exact hp.upper hv

end QuantumLearning.GuardedPhase.Visibility

#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.bit
#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.ordinary
#print axioms QuantumLearning.GuardedPhase.Visibility.Visible.experimental_maximum
