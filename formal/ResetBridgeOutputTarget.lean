import ResetBridgeOutputAxes
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable [DecidableEq ι]

omit [DecidableEq b] in
theorem path_channel {P : ω → Matrix b a ℂ} (hp : ∑ i, (P i)ᴴ * P i = 1) :
    CPTP (decode (output P)) := by
  rw [← picture_apply,decode_picture]
  exact ⟨Radius.Slot.applyK_positive _, channelMap_trace hp⟩

def specimen (a : Type) [Fintype a] [DecidableEq a] (C : Mat n) :
    Operation a (a × n × n) :=
  decode (outer (attach a C) (attach a C))

def changes (a : Type) [Fintype a] [DecidableEq a] (m : ℕ) (C : Mat n)
    (u : ι ↪ Fin p) (H : ι → Mat n) (j : Fin p) : Operation a (a × n × n) :=
  decode (deriv (fun z => desired a m C u H (Pi.single j z)) 0)

theorem specimen_channel (a : Type) [Fintype a] [DecidableEq a] (hs : Suitable C H) :
    CPTP (specimen a C) := by
  have ht := target_isometry (a := a) hs.state (V := (1:Mat n)) (by simp) 1
  rw [target_one] at ht
  have hp := path_channel (P := fun _ : Unit => attach a C) (by rw [Fintype.sum_unique,ht])
  rw [output,Fintype.sum_unique] at hp
  exact hp

theorem local_target (hs : Suitable C H) (u : ι ↪ Fin p) {R : Paths n a (a × n × n) ω m}
    (he : ∀ θ, experiment R u H θ = desired a m C u H θ) :
    Local (sensor u H) (specimen a C) (changes a m C u H) (repeatOutput R) := by
  refine ⟨?_,?_⟩
  · change experiment R u H 0 = _
    rw [he,desired,sensor_zero,target_one,specimen,picture_decode]
  intro i
  change HasDerivAt (fun z => experiment R u H (Pi.single i z)) _ _
  simp only [he,changes,picture_decode]
  exact (desired_differentiable a hs m u i).hasDerivAt

omit [DecidableEq ι] in
theorem local_matches {R : Paths n a (a × n × n) ω m}
    (hl : Local (sensor u H) (specimen a C) (changes a m C u H) (repeatOutput R)) :
    Matches R C u H := by
  refine ⟨hl.1.trans ?_,fun i => (hl.2 i).deriv.trans ?_⟩
  · rw [desired,sensor_zero,target_one,specimen,picture_decode]
  exact picture_decode _

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.path_channel
#print axioms QuantumLearning.Reset.Output.specimen_channel
#print axioms QuantumLearning.Reset.Output.local_target
#print axioms QuantumLearning.Reset.Output.local_matches
