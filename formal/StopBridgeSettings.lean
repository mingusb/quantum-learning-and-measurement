import StopBridgeMenu

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open CombFactor

variable {E α T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Nonempty α] [TopologicalSpace T]

/-- Compact sets of continuously varying settings at one fixed time.
Only the value and first derivative at the operating point need to
depend continuously on the setting. -/
structure Settings (E α T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [DecidableEq α] [TopologicalSpace T] where
  U : T → E → Mat α
  W : T → E →L[ℝ] Mat α
  unitary : ∀ t x, (U t x)ᴴ * U t x = 1
  tangent : ∀ t, HasFDerivAt (U t) (W t) 0
  nominal : Continuous fun t => U t 0
  derivative : ∀ v, Continuous fun t => W t v

namespace Settings
variable (s : Settings E α T)

def gate (t : T) : Gate E where
  space := α
  finite := inferInstance
  dec := inferInstance
  inhabited := inferInstance
  U := s.U t
  W := s.W t
  unitary := s.unitary t
  tangent := s.tangent t

abbrev Inputs (α : Type) [Fintype α] := Bool → {x : Ket α // ‖x‖ = 1}

variable [FiniteDimensional ℝ E]

def gain (x : T × Inputs α) := (s.gate x.1).gain x.2

theorem gain_continuous : Continuous s.gain := by
  apply continuous_clm_apply.mpr
  intro v
  have ht : Continuous fun t => StopHull.Unitary.generator (s.U t 0) (s.W t v) := by
    unfold StopHull.Unitary.generator
    exact (continuous_const (y := Complex.I)).smul (s.nominal.star.mul (s.derivative v))
  have he (b : Bool) : Continuous fun x : T × Inputs α =>
      (star (x.2 b).val.ofLp ⬝ᵥ
        (StopHull.Unitary.generator (s.U x.1 0) (s.W x.1 v) *ᵥ (x.2 b).val.ofLp)).re := by
    have h := ht.comp (continuous_fst (Y := Inputs α))
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact (he false).sub (he true)

theorem compact [CompactSpace T] : IsCompact (responses (Set.range s.gate)) := by
  have he : responses (Set.range s.gate) = Set.range s.gain := by
    ext z
    constructor
    · rintro ⟨a,⟨t,rfl⟩,u,rfl⟩
      exact ⟨(t,u),rfl⟩
    · rintro ⟨⟨t,u⟩,rfl⟩
      exact ⟨_,⟨t,rfl⟩,u,rfl⟩
  rw [he]
  let : CompactSpace ↥{x : Ket α | ‖x‖ = 1} :=
    isCompact_iff_compactSpace.mp (by simpa [Metric.sphere] using isCompact_sphere (0 : Ket α) 1)
  exact isCompact_range s.gain_continuous

def menu [CompactSpace T] [Nonempty T] : Menu E where
  choices := Set.range s.gate
  inhabited := Set.range_nonempty _
  compact := s.compact

end Settings

#print axioms Settings.gain_continuous
#print axioms Settings.compact
end QuantumLearning.StopBridge
