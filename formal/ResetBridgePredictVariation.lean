import ResetBridgePredictEvent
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

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem variation_bound (hx : ∑ y, P y X = 1) (hy : ∑ y, P y Y = 1)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    |expect P d Y - expect P d X| ≤ variation P X Y := by
  have he : 2 * (expect P d Y - expect P d X) =
      ∑ y, (2*d y-1) * (P y Y - P y X) := by
    simp only [_root_.sub_mul,_root_.one_mul,Finset.sum_sub_distrib,_root_.mul_sub,
      _root_.mul_assoc,← Finset.mul_sum,hy,hx,expect]
    ring
  rw [variation,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← abs_of_pos
    (show (0:ℝ) < 2 by norm_num),← abs_mul,he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith only [(hd y).1],by linarith only [(hd y).2]⟩))

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem accuracy_iff (hx : Laws B X) (hy : Laws B Y) :
    Accuracy B X Y ε ↔ ∀ (Ω : Type) [Fintype Ω] (P : Ω → Mat A → ℝ),
      B Ω P → variation P X Y ≤ ε := by
  refine ⟨fun h _ _ _ hp => h.total_variation hp,?_⟩
  rintro h _ ⟨_,_,P,_,hp,hd,rfl⟩
  exact (variation_bound (hx _ P hp).2 (hy _ P hp).2 hd).trans (h _ _ hp)

omit [Fintype A] [DecidableEq A] [Nonempty A] in
theorem Accuracy.loss (h : Accuracy B X Y ε) (hx : Laws B X) (hy : Laws B Y)
    (hp : B Ω P) {a b : ℝ} (hab : a < b) (hd : ∀ y, d y ∈ Set.Icc a b) :
    |expect P d Y - expect P d X| ≤ (b-a)*ε := by
  have hb := sub_pos.mpr hab
  let f y := (d y-a)/(b-a)
  have hf (y) : f y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hd y).1) hb.le,(div_le_one hb).mpr (sub_le_sub (hd y).2 le_rfl)⟩
  have he (Z : Mat A) (hz : Laws B Z) : (b-a)*expect P f Z = expect P d Z - a := by
    simp only [expect,Finset.mul_sum,← _root_.mul_assoc,f,mul_div_cancel₀ _ hb.ne']
    simp only [_root_.sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,(hz _ _ hp).2,_root_.mul_one]
  have ht := mul_le_mul_of_nonneg_left (h.bound hp hf) hb.le
  rwa [← abs_of_pos hb,← abs_mul,_root_.mul_sub,he _ hy,he _ hx,sub_sub_sub_cancel_right,
      abs_of_pos hb] at ht

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.variation_bound
#print axioms QuantumLearning.Reset.CalibrationDecisions.accuracy_iff
#print axioms QuantumLearning.Reset.CalibrationDecisions.Accuracy.loss
