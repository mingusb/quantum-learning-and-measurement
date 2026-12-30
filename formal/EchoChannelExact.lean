import EchoChannelReplacement

/-!
# Exact cases

An isometric success branch leaves every failure Kraus operator zero.
This holds for the nominal input device at every budget and for every
alternative at budget one.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {k a h r : Type} [Fintype k] [Fintype a] [DecidableEq a]
  [Fintype h] [DecidableEq h] [Fintype r] [DecidableEq r]

omit [DecidableEq h] [Fintype a] in
lemma channel_others_zero {R : Option k → Matrix h a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (hs : (R none)ᴴ * R none = 1) (i : k) :
    R (some i) = 0 := by
  have hh := channelRest_gram hr
  rw [← channelStack_gram, hs, sub_self, Matrix.conjTranspose_mul_self_eq_zero] at hh
  ext y j
  exact congrArg (fun M => M (y,i) j) hh

omit [DecidableEq h] in
theorem channelAmplify_exact {R : Option k → Matrix h a ℂ} {T : Matrix h a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (ht : Tᴴ * T = 1) (hs : R none = T)
    (X : Mat (a × r)) : channelAmplify R X = channelTarget T X := by
  have hz := channel_others_zero hr (hs.symm ▸ ht)
  rw [channelAmplify, channelMap, Fintype.sum_option, hs]
  simp [hz, channelTarget, channelTail]

variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
  {K : Matrix h (Slots m n × a) ℂ} {U V : Mat n}
  {L : Matrix (n × n × a) a ℂ} {C : Matrix h (n × n × a) ℂ}
  {D : Mat (n × n × a)}

theorem ChannelEcho.exact_nominal (he : ChannelEcho K U L C)
    (hd : Cᴴ * C + Dᴴ * D = 1) (hu : Uᴴ * U = 1) (o : h) (X : Mat (a × r)) :
    channelAmplify (channelReplacement m L C D o U U) X =
      channelTarget (channelOutput K U) X := by
  apply channelAmplify_exact (he.replacement_complete hd hu hu o) (he.output U hu)
  rw [channelReplacement, channelDecoder, pureGate_nominal hu, he.nominal]

theorem ChannelEcho.exact_one {K : Matrix h (Slots 1 n × a) ℂ} (he : ChannelEcho K U L C)
    (hd : Cᴴ * C + Dᴴ * D = 1) (ht : ChannelTest K) (hu : Uᴴ * U = 1)
    (hv : Vᴴ * V = 1) (o : h) (X : Mat (a × r)) :
    channelAmplify (channelReplacement 1 L C D o U V) X =
      channelTarget (channelOutput K V) X := by
  apply channelAmplify_exact (he.replacement_complete hd hu hv o) (he.output V hv)
  have hz := he.approx (by decide) ht hu hv
  simp at hz
  exact sub_eq_zero.mp hz

#print axioms ChannelEcho.exact_nominal
#print axioms ChannelEcho.exact_one

end Phase.UnitaryMemory
