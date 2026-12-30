import StopBridgeParallel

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

lemma norm_swap (X Y : Mat A) : traceNorm (X - Y) = traceNorm (Y - X) := by
  rw [← neg_sub Y X]
  simp only [traceNorm,CFC.abs_neg]

def output (K : Matrix (B × ι) (Slots m D × A) ℂ) (V : Mat D) :=
  reduced (channelOutput K V)

variable {K : Matrix (B × ι) (Slots m D × A) ℂ} {U V : Mat D}

omit [DecidableEq B] [DecidableEq ι] in
lemma output_valid (hm : 0 < m) (ht : ChannelTest K) (hv : Vᴴ * V = 1) :
    Valid (output K V) := by
  obtain ⟨_,_,he⟩ := channel_echo_exists hm ht hv
  exact reduced_valid (he.output V hv)

def channelDesign {L : Matrix (D × D × A) A ℂ}
    {C : Matrix (B × ι) (D × D × A) ℂ} {P : Mat (D × D × A)}
    (he : ChannelEcho K U L C) (hp : Cᴴ * C + Pᴴ * P = 1) (o : B × ι) :
    Simulator D A B where
  R := D × A
  κ := Option (D × D × A) × ι
  prep := L
  post := compose channelOmit (channelDecoder o C P)
  isometry := he.encoder
  complete := compose_complete channelOmit_complete (channelDecoder_complete o hp)

lemma channelDesign_wire {L : Matrix (D × D × A) A ℂ}
    {C : Matrix (B × ι) (D × D × A) ℂ} {P : Mat (D × D × A)}
    (he : ChannelEcho K U L C) (hp : Cᴴ * C + Pᴴ * P = 1) (o : B × ι)
    (X : Mat (A × R)) (V : Mat D) :
    applyWith ((channelDesign he hp o).install m U V) X =
      channelDiscard (channelAmplify (channelReplacement m L C P o U V) X) := by
  have hw : (channelDesign he hp o).branch (pureGate m U V) =
      compose channelOmit (channelReplacement m L C P o U V) := by
    funext i
    exact Matrix.mul_assoc _ _ _
  rw [Simulator.install,Simulator.response,apply_operator,hw]
  exact amplify_compose channelOmit (channelReplacement m L C P o U V) X

def localCost (m : ℕ) (δ : ℝ) : ℝ := 3 / 2 * ((m : ℝ) * δ)^2

lemma localCost_nonneg (m : ℕ) (δ : ℝ) : 0 ≤ localCost m δ := by
  unfold localCost
  positivity

def Approximates (m : ℕ) (U : Mat D) (S : Simulator D A B) (T : Mat D → Mat (B × A)) :
    Prop :=
  ∀ V : Mat D, Vᴴ * V = 1 →
    Uniform (S.install m U V) (T V) (localCost m ‖V - U‖)

theorem channel_design [Nonempty B] [Nonempty ι]
    (hm : 0 < m) (ht : ChannelTest K) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator D A B, Approximates m U S (output K) := by
  obtain ⟨L,C,he⟩ := channel_echo_exists hm ht hu
  obtain ⟨P,hp⟩ := he.completion
  let o : B × ι := Classical.choice inferInstance
  refine ⟨channelDesign he hp o,?_⟩
  intro V hv R _ _ X
  rw [norm_swap,channelDesign_wire,output,apply_reduced]
  exact (he.discard_error hp hm ht hu hv o X).trans
    (mul_le_mul_of_nonneg_right (channelRadius_le _ _) (norm_nonneg' X))

#print axioms channelDesign_wire
#print axioms channel_design
end Phase.Radius
