import EchoChannelExact
import EchoChannelDiscard

/-!
# Powered simulation for a joint quantum-output experiment

An external input of dimension a is supplied to the joint map K. Its
purified output has factors b for the accessible system and e for the
environment. One fixed isometry and one fixed complete Kraus decoder
work for every alternative V, every finite reference and every input
matrix on the input-reference space. Both outputs discard e.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n a b e r : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e] [Fintype r] [DecidableEq r]
  {m : ℕ} {K : Matrix (b × e) (Slots m n × a) ℂ} {U V : Mat n}
  {L : Matrix (n × n × a) a ℂ} {C : Matrix (b × e) (n × n × a) ℂ}
  {D : Mat (n × n × a)}

theorem ChannelEcho.discard_error (he : ChannelEcho K U L C)
    (hd : Cᴴ * C + Dᴴ * D = 1) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (o : b × e) (X : Mat (a × r)) :
    channelTraceNorm (channelDiscard (channelTarget (channelOutput K V) X) -
      channelDiscard (channelAmplify (channelReplacement m L C D o U V) X)) / 2 ≤
        channelRadius m ‖V - U‖ * channelTraceNorm X :=
  (div_le_div_of_nonneg_right (channelDiscard_bound _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (he.replacement_error hd hm ht hu hv o X)

/-- In particular the inaccessible reference can be entangled with
the entire external input. -/
theorem ChannelEcho.pure_error (he : ChannelEcho K U L C)
    (hd : Cᴴ * C + Dᴴ * D = 1) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (o : b × e) (x : Ket (a × r)) (hx : ‖x‖ = 1) :
    channelTraceNorm (channelDiscard (outerKet (act (channelTail (channelOutput K V)) x)) -
      channelDiscard (channelAmplify (channelReplacement m L C D o U V) (outerKet x))) / 2 ≤
        3 / 2 * ((m : ℝ) * ‖V - U‖) ^ 2 := by
  have h := he.discard_error hd hm ht hu hv o (outerKet x)
  rw [channelTarget_pure, channelTraceNorm_outer, hx, one_pow, mul_one] at h
  exact h.trans (channelRadius_le m _)

/-- A single installation works uniformly. The private space accompanying
the powered query has the explicit index n × a. The last inequality is
homogeneous in the matrix input and uniform over all finite references. -/
theorem channel_simulation [Nonempty b] [Nonempty e]
    (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) :
    ∃ (L : Matrix (n × n × a) a ℂ) (C : Matrix (b × e) (n × n × a) ℂ)
      (D : Mat (n × n × a)) (o : b × e),
      ChannelEcho K U L C ∧ Cᴴ * C + Dᴴ * D = 1 ∧
      (∑ i, (channelDecoder o C D i)ᴴ * channelDecoder o C D i = 1) ∧
      ∀ V : Mat n, Vᴴ * V = 1 →
        (∑ i, (channelReplacement m L C D o U V i)ᴴ * channelReplacement m L C D o U V i = 1) ∧
        ∀ (z : Type) [Fintype z] [DecidableEq z] (X : Mat (a × z)),
          channelTraceNorm (channelDiscard (channelTarget (channelOutput K V) X) -
            channelDiscard (channelAmplify (channelReplacement m L C D o U V) X)) / 2 ≤
              channelRadius m ‖V - U‖ * channelTraceNorm X := by
  obtain ⟨L,C,he⟩ := channel_echo_exists hm ht hu
  obtain ⟨D,hd⟩ := he.completion
  let o : b × e := Classical.choice inferInstance
  refine ⟨L,C,D,o,he,hd,channelDecoder_complete o hd,fun V hv =>
    ⟨he.replacement_complete hd hu hv o,?_⟩⟩
  intro z _ _ X
  exact he.discard_error hd hm ht hu hv o X

#print axioms ChannelEcho.pure_error
#print axioms channel_simulation

end Phase.UnitaryMemory
