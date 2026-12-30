import LearnBridgeLottery

/-!
# Error of a randomized conjugation on a single interval
-/

open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Volterra

open Series Probe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Op E} {l b r t a x : ℝ} {m n : ℕ}

variable {ι : Type*} [Fintype ι] (p : Lottery ι) {G : ι → ℝ → Op E}

omit [CompleteSpace E] in
theorem mean_derivation (D : ι → Op E) :
    derivation (p.average D) = p.average (fun i => derivation (D i)) := by
  have h := p.map (W := Action E) ((right (E := E) - left).restrictScalars ℝ) D
  exact h

omit [CompleteSpace E] in
theorem derivation_sub (D H : Op E) :
    derivation D - derivation H = derivation (D-H) := by
  simp only [derivation, map_sub]
  abel

theorem averaged_jet (hg : ∀ i, Generator (G i) a) (hsg : ∀ i, Skew (G i)) (hl : l ≤ r) :
    ‖p.average (fun i => channel (G i) l r) -
      (1 + derivation (∫ t in Ico l r, p.average (fun i => G i t)))‖ ≤ tail (2*a*(r-l)) 2 := by
  have hi (i) : IntegrableOn (G i) (Ico l r) := Probe.Generator.local_integrable (hg i) l r
  rw [p.integral hi, mean_derivation, ← p.constant (1:Action E), ← p.add]
  exact p.norm_sub (fun i => channel_jet (hg i) (hsg i) hl)

theorem mix_error (hg : ∀ i, Generator (G i) a) (hsg : ∀ i, Skew (G i))
    (hf : Generator F a) (hsf : Skew F) (hl : l ≤ r) :
    ‖p.average (fun i => channel (G i) l r) - channel F l r‖ ≤
    2 * tail (2*a*(r-l)) 2 +
    2 * ‖(∫ t in Ico l r, p.average (fun i => G i t)) - (∫ t in Ico l r, F t)‖ := by
  let D := ∫ t in Ico l r, p.average (fun i => G i t)
  let H := ∫ t in Ico l r, F t
  let V := p.average (fun i => channel (G i) l r)
  let W := channel F l r
  let B := tail (2*a*(r-l)) 2
  have hd : ‖V - (1 + derivation D)‖ ≤ B := averaged_jet p hg hsg hl
  have hh : ‖W - (1 + derivation H)‖ ≤ B := channel_jet hf hsf hl
  have hlin : ‖(1 + derivation D) - (1 + derivation H)‖ ≤ 2 * ‖D-H‖ := by
    rw [add_sub_add_left_eq_sub, derivation_sub]
    exact derivation_norm _
  refine (norm_sub_le_norm_sub_add_norm_sub V (1+derivation D) W).trans ?_
  have hz := (norm_sub_le_norm_sub_add_norm_sub (1+derivation D) (1+derivation H) W)
  rw [norm_sub_rev W _] at hh
  exact (add_le_add hd (hz.trans (add_le_add hlin hh))).trans_eq (by change B + (2 * ‖D-H‖ + B) = 2 * B + 2 * ‖D-H‖; ring)

#print axioms averaged_jet
#print axioms mix_error

end QuantumLearning.Control.Volterra
