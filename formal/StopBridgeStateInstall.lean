import StopBridgeCopies

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}
open Phase.Operations

variable {K : Matrix (B × ι) (Slots m D) ℂ} {U V W : Mat D}
  {C : Matrix (B × ι) (D × D) ℂ} {P : Mat (D × D)}

def state (K : Matrix (B × ι) (Slots m D) ℂ) (V : Mat D) :=
  omitEnv (outerKet (echoState K V))

def installed (S : Simulator D Unit B) (m : ℕ) (U : Mat D) := source ∘ S.install m U

lemma state_valid (ht : JointTester (fun _ : Unit => Kᴴ * K)) (hv : Vᴴ * V = 1) :
    Density (state K V) := by
  apply Density.partial
  exact ⟨outer_positive _,by rw [outer_normal,echoState_unit ht hv]; simp⟩

omit [DecidableEq B] in
lemma installed_valid (S : Simulator D Unit B) (m : ℕ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    Density (installed S m U V) := (S.install_valid m hu hv).state

def stateDesign (he : Echo K U W C) (hu : Uᴴ * U = 1) (hp : Cᴴ * C + Pᴴ * P = 1) :
    Simulator D Unit B where
  R := D
  κ := Option (D × D) × ι
  prep := column (pureVec W)
  post := compose channelOmit (restored C (echoState K U) P)
  isometry := column_isometry he.unit
  complete := compose_complete channelOmit_complete (restored_complete (he.output U hu) hp)

theorem stateDesign_wire (he : Echo K U W C) (hu : Uᴴ * U = 1) (hp : Cᴴ * C + Pᴴ * P = 1)
    (hv : Vᴴ * V = 1) :
    installed (stateDesign he hu hp) m U V =
      omitEnv (resetState (act C (pureKet W (pureGate m U V))) (echoState K U)) := by
  have h := source_circuit (stateDesign he hu hp) (pureVec W) rfl (pureGate m U V)
  refine h.trans ?_
  change channelMap (compose channelOmit (restored C (echoState K U) P))
    (outerKet (act ((pureGate m U V) ⊗ₖ (1 : Mat D)) (pureVec W))) = _
  rw [map_compose,omission,← pureKet_act,restored_pure hp _ (he.probe_unit
    (pureGate_unitary hu hv))]

def stateDrift (m n : ℕ) (r : ℝ) : ℝ :=
  Real.sqrt (n * (((m:ℝ)*((m:ℝ)-1)*r^2)^2 + ((m:ℝ)*r)^4))

theorem state_design (hm : 0 < m) (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D Unit B, ∀ V : Mat D, Vᴴ * V = 1 → ∀ n : ℕ,
      traceNorm (copies n (installed S m U V) - copies n (state K V)) / 2 ≤
        stateDrift m n ‖V - U‖ := by
  obtain ⟨W,C,he,hh⟩ := powered_simulation hm ht hu
  obtain ⟨P,hp⟩ := positive_factor he.defect
  have hc : Cᴴ * C + Pᴴ * P = 1 := by rw [← hp]; abel
  refine ⟨stateDesign he hu hc,fun V hv n => ?_⟩
  rw [norm_swap,stateDesign_wire he hu hc hv,state]
  exact (div_le_div_of_nonneg_right (discard_contract _ _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((hh V hv).2.2 n)

#print axioms stateDesign_wire
#print axioms state_design
end Phase.Radius
