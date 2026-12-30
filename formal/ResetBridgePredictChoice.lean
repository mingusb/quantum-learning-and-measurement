import ResetBridgePredictUtility
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}

structure Certified (B : Procedures (Mat A)) (X Y : Mat A) (ε : ℝ) : Prop where
  actual : Laws B X
  model : Laws B Y
  accurate : Accuracy B X Y ε

variable {e : (Model V → ℝ) → ℝ} {good : Model V → Prop}

omit [Fintype A] [Nonempty A] in
theorem transfer (he : Expectation e) (h : e (miss good) ≤ ξ)
    {f g : Model V → ℝ} (hξ : ε ≤ 1)
    (h₁ : ∀ W, |f W - g W| ≤ 1)
    (h₂ : ∀ W, good W → |f W - g W| ≤ ε) :
    |e f - e g| ≤ ε + (1-ε)*ξ := by
  have hh (W : Model V) : |f W - g W| ≤ ε + (1-ε)*miss good W := by
    by_cases hw : good W
    · simpa only [miss_refl hw,mul_zero,add_zero] using h₂ W hw
    simpa [miss,hw] using h₁ W
  have hc : e (fun W => |f W - g W|) ≤ ε + (1-ε)*ξ := by
    refine (he.mono hh).trans ?_
    rw [he.const_add,he.smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hξ))
  refine abs_le.mpr ⟨?_,?_⟩
  · have hn : e (fun W => g W - f W) ≤ ε + (1-ε)*ξ :=
      (he.mono (g := fun W => |f W - g W|) fun W =>
        by rw [abs_sub_comm];exact le_abs_self _).trans hc
    rw [he.sub] at hn
    linarith only [hn]
  rw [← he.sub]
  exact (he.mono fun _ => le_abs_self _).trans hc

omit [Fintype A] [Nonempty A] in
theorem selection (he : Expectation e) (h : e (miss good) ≤ ξ)
    (hε' : ε ≤ 1)
    {menu : Model V → Procedures (Mat A)}
    {report : Model V → Mat A → ℝ} (hr : ∀ W, Event (menu W) (report W))
    (hx : ∀ W, Laws (menu W) X) (hw : ∀ W, Laws (menu W) W.val)
    (hc : ∀ W, good W → Accuracy (menu W) X W.val ε) :
    |e (fun W => report W W.val) - e (fun W => report W X)| ≤ ε + (1-ε)*ξ := by
  refine transfer he h hε' ?_ (fun W hh => hc W hh _ (hr W))
  intro W
  obtain ⟨ha,hb⟩ := (hr W).probability (hx W)
  obtain ⟨hu,hv⟩ := (hr W).probability (hw W)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.transfer
#print axioms QuantumLearning.Reset.CalibrationDecisions.selection
