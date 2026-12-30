import CombFactorIdle
import CombFactorHalfplane

/-!
# Physical device class for the converse

Within each turn the allowed operations are common isometries and
exposures witnessed by the evolution equation. Sequential composition
and arbitrary spectator registers are allowed. A tester can adapt at
every output. No uniform bound on any memory dimension is required.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

inductive Built : (A B : Register) → Update A B → Prop where
  | free {A B : Register} {M : Matrix B A ℂ} (h : Isometric M) : Built A B (.free M)
  | exposure {A B : Register} {u : Update A B}
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      {D : Dynamics V} {enter : Ket A →ₗᵢ[ℂ] V} {emit : V →ₗᵢ[ℂ] Ket B}
      (h : Exposed u D enter emit) : Built A B u
  | seq {A B C : Register} {u : Update A B} {v : Update B C}
      (hu : Built A B u) (hv : Built B C v) : Built A C (u.thenDo v)
  | idle {A B I O F : Register} {u : Update A B} (hu : Built A B u)
      (i : I ≃ F × A) (o : O ≃ F × B) : Built I O (u.idle i o)

theorem Built.valid {A B : Register} {u : Update A B} (h : Built A B u) : u.Valid := by
  induction h with
  | free h => exact Update.free_valid h
  | exposure h => exact h.valid
  | seq _ _ hu hv => exact hu.thenDo hv
  | idle _ i o hu => exact hu.idle i o

def Process.Physical : {P : List Port} → {R : Register} → Process P R → Prop
  | _, _, .start => True
  | _, _, @Process.add _ R p D pre u =>
      pre.Physical ∧ Built (pairReg p.input R) (pairReg p.output D) u

theorem Process.Physical.valid {d : Process P R} (h : d.Physical) : d.Valid := by
  induction d with
  | start => trivial
  | add _ _ _ _ ih =>
    rw [Process.Physical] at h
    exact ⟨ih h.1, h.2.valid⟩

structure Device (P : List Port) where
  memory : Register
  process : Process P memory
  physical : process.Physical

namespace Device

def response (d : Device P) (κ : ℝ) : Response P := d.process.response κ
def fees (d : Device P) : Set ℝ :=
  {a | ∃ (G : Register) (t : Tester P G), t.spend d.process = a}

theorem valid (d : Device P) : d.process.Valid := d.physical.valid

theorem causal (d : Device P) (κ : ℝ) : (d.response κ).Causal := d.valid.causal κ

theorem positive (d : Device P) (κ : ℝ) (z : ℂ) :
    ((d.response κ).top z).PosSemidef := by
  rw [response, Process.response_top]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem lower (d : Device P) (hk : 0 < κ) (t : Tester P G) :
    t.spend d.process ∈ upperBounds (dualValues κ t.F (d.response κ).top) :=
  d.valid.lower hk t

theorem lower_peak (d : Device P) (hk : 0 < κ) {E : ℝ} (h : E ∈ upperBounds d.fees) :
    E ∈ upperBounds (allDualValues κ (d.response κ)) := by
  rintro _ ⟨_, ⟨G,t,rfl⟩, hx⟩
  exact (d.lower hk t hx).trans (h ⟨G,t,rfl⟩)

end Device

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.Built.valid
#print axioms QuantumLearning.CombFactor.Device.lower
#print axioms QuantumLearning.CombFactor.Device.lower_peak

