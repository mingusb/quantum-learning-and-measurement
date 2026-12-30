import ResetBridgeFiniteInvisible
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
variable {e : history p ≃ B × T × A}
open MeasureTheory Block.Learn
variable {I : Type} [MeasurableSpace I] {t : ℕ}
  {Z W : Sq p ℂ}

lemma early {d : ℕ} (hr : 0 < R) (h : R ≤ d^2) :
    Block.Learn.target d R ε = (d:ℝ)^3 / Real.sqrt R / ε^2 := by
  rw [Block.Learn.target]
  have hs : Real.sqrt R ≤ d :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h⟩
  rw [max_eq_right]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by ring)

lemma plateau {d : ℕ} (hr : 0 < R) (h : d^2 ≤ R) :
    Block.Learn.target d R ε = (d:ℝ)^2 / ε^2 := by
  rw [Block.Learn.target]
  have hs : (d:ℝ) ≤ Real.sqrt R :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast h)
  rw [max_eq_left]
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring : (d:ℝ)^3 = (d:ℝ)^2 * d))
    (mul_le_mul_of_nonneg_left hs (sq_nonneg _))

def smallError : ℝ := 1 / (4 * Block.Lower.scale)

lemma uniform_constants (hη : 0 < η) :
    0 < smallError ∧ 0 < Block.Learn.lowerConstant ∧ 0 < Block.Learn.constant η := by
  have := Block.Lower.scale_pos
  unfold smallError Block.Learn.lowerConstant Block.Learn.constant Block.Learn.confidence
  exact ⟨by positivity,by positivity,by positivity⟩

lemma small_iff : ε < smallError ↔ Block.Lower.scale * (2*ε) < 1/2 := by
  have := Block.Lower.scale_pos
  rw [smallError,lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.early
#print axioms QuantumLearning.Reset.FinitePorts.plateau
#print axioms QuantumLearning.Reset.FinitePorts.uniform_constants
#print axioms QuantumLearning.Reset.FinitePorts.small_iff
