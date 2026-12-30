import StopBridgeSource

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

def Uniform (C T : Mat (B × A)) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (A × R)),
    traceNorm (applyWith C X - applyWith T X) / 2 ≤ ε * traceNorm X

def Stable (F : Mat κ → Mat η) : Prop :=
  (∀ X, traceNorm (F X) ≤ traceNorm X) ∧
  ∀ X Y, traceNorm (F X - F Y) ≤ traceNorm (X - Y)

inductive Network (C T : Mat (B × A)) :
    {P Q : Type} → [Fintype P] → [DecidableEq P] → [Fintype Q] → [DecidableEq Q] →
      ℕ → (Mat P → Mat Q) → (Mat P → Mat Q) → Prop where
  | fixed {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
      {F : Mat P → Mat Q} (hf : Stable F) : Network C T 0 F F
  | call {P : Type} [Fintype P] [DecidableEq P] :
      Network C T 1 (applyWith (R:=P) C) (applyWith (R:=P) T)
  | link {P Q W : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
      [Fintype W] [DecidableEq W] {j k : ℕ} {F G : Mat P → Mat Q} {H J : Mat Q → Mat W} :
      Network C T j F G → Network C T k H J → Network C T (j + k) (H ∘ F) (J ∘ G)

variable {C T : Mat (B × A)} {F G : Mat κ → Mat η} {ε : ℝ}

omit [DecidableEq ι] in
lemma stable_channel {K : ι → Matrix η κ ℂ} (hk : ∑ i, (K i)ᴴ * K i = 1) :
    Stable (channelMap K) := by
  refine ⟨channelMap_contract hk,fun X Y => ?_⟩
  have h : channelMap K (X - Y) = channelMap K X - channelMap K Y := by
    simp [channelMap,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
  rw [← h]
  exact channelMap_contract hk _

omit [DecidableEq ι] in
lemma Network.process {K : ι → Matrix η κ ℂ} (hk : ∑ i, (K i)ᴴ * K i = 1) :
    Network C T 0 (channelMap K) (channelMap K) :=
  .fixed (stable_channel hk)

lemma Valid.stable (hc : Valid C) : Stable (applyWith (R:=R) C) := by
  refine ⟨hc.contract,fun X Y => ?_⟩
  rw [← apply_sub]
  exact hc.contract _

theorem Network.stable (h : Network C T n F G) (hc : Valid C) (ht : Valid T) :
    Stable F ∧ Stable G := by
  induction h with
  | fixed h => exact ⟨h,h⟩
  | call => exact ⟨hc.stable,ht.stable⟩
  | link _ _ ih1 ih2 =>
      exact ⟨⟨fun X => (ih2.1.1 _).trans (ih1.1.1 X),
        fun X Y => (ih2.1.2 _ _).trans (ih1.1.2 X Y)⟩,
        ⟨fun X => (ih2.2.1 _).trans (ih1.2.1 X),
        fun X Y => (ih2.2.2 _ _).trans (ih1.2.2 X Y)⟩⟩

theorem Network.hybrid (h : Network C T n F G) (hc : Valid C) (ht : Valid T)
    (he : 0 ≤ ε) (hu : Uniform C T ε) (X : Mat κ) :
    traceNorm (F X - G X) / 2 ≤ n * ε * traceNorm X := by
  induction h with
  | fixed h => simp [norm_zero]
  | call => simpa using hu _ X
  | @link P Q W _ _ _ _ _ _ j k F G H J h1 h2 ih1 ih2 =>
      have a := (h1.stable hc ht).1.1 X
      have b := (h2.stable hc ht).2.2 (F X) (G X)
      have c := mul_le_mul_of_nonneg_left a (mul_nonneg (Nat.cast_nonneg k) he)
      simp only [Function.comp_apply,Nat.cast_add]
      linarith only [ih1 X, ih2 (F X), b, c, triangle (H (F X)) (J (F X)) (J (G X))]

theorem Network.bound (h : Network C T n F G) (hc : Valid C) (ht : Valid T)
    (he : 0 ≤ ε) (hu : Uniform C T ε) (X : Mat κ) :
    traceNorm (F X - G X) / 2 ≤ min 1 (n * ε) * traceNorm X := by
  rw [min_mul_of_nonneg _ _ (norm_nonneg' X),one_mul]
  refine le_min ?_ (h.hybrid hc ht he hu X)
  obtain ⟨a,b⟩ := h.stable hc ht
  have c : traceNorm (F X - G X) ≤ traceNorm (F X) + traceNorm (G X) :=
    channelTraceNorm_sub _ _
  linarith only [a.1 X,b.1 X,c]

#print axioms Network.process
#print axioms Network.hybrid
#print axioms Network.bound
end Phase.Radius
