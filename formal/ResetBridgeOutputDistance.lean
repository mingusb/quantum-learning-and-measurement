import ResetBridgeOutputStableLevels
import ResetBridgeDiamondMax
import StopBridgeSlotRadius
import StopBridgeRadiusLimit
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
open _root_.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open Testing Testing.Diamond

def scaled (C : Mat (b × a)) := (Fintype.card b : ℂ) • C

omit [DecidableEq b] [DecidableEq a] [Fintype d] [DecidableEq d] in
theorem scaled_amplify [Nonempty b] (C : Mat (b × a)) (X : Mat (a × d)) :
    Block.Last.channel (scaled C) X = applyWith C X := by
  ext i j
  simp only [Block.Last.channel,scaled,applyWith,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,mul_assoc,← Finset.mul_sum]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

theorem scaled_proc (hc : Valid C) :
    proc (space b a) (scaled C) := by
  obtain ⟨hp,he⟩ := (Slot.valid_iff C).mp hc
  refine device.mpr ⟨(hp.smul (show 0 ≤ (Fintype.card b : ℂ) by positivity)).nonneg,?_⟩
  have hx : traceOut C = 1 := by
    ext x y
    simpa only [traceOut,Matrix.of_apply,Slot.marginal_apply,Matrix.one_apply,eq_comm] using Matrix.ext_iff.mpr he y x
  change traceOut ((Fintype.card b : ℂ) • C) = _
  rw [traceOut_smul,hx]

variable [Nonempty b] [Nonempty a]

theorem distance_maximum (hc : Valid C) (ht : Valid T) :
    IsGreatest {z : ℝ | ∃ X : Mat (a × a), traceNorm X ≤ 1 ∧
      traceNorm (applyWith C X - applyWith T X) / 2 = z}
      (tAll (space b a) 1 (scaled T) (scaled C)) := by
  have hx := scaled_proc hc
  have hy := scaled_proc ht
  have h := stabilized (hx.1.isHermitian.sub hy.1.isHermitian)
  rw [(single_identity (proper b a) hy hx).1]
  constructor
  · obtain ⟨Z,hz,he⟩ := h.1
    rw [channel_sub,scaled_amplify,scaled_amplify] at he
    exact ⟨Z,hz,by rw [he]⟩
  rintro _ ⟨Z,hz,rfl⟩
  rw [← scaled_amplify,← scaled_amplify,← channel_sub]
  exact div_le_div_of_nonneg_right (h.2 ⟨Z,hz,rfl⟩) (by norm_num)

theorem distance_eq (hc : Valid C) (ht : Valid T) :
    distance C T = tAll (space b a) 1 (scaled T) (scaled C) :=
  (distance_maximum hc ht).csSup_eq

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.scaled_amplify
#print axioms QuantumLearning.Reset.Output.scaled_proc
#print axioms QuantumLearning.Reset.Output.distance_maximum
#print axioms QuantumLearning.Reset.Output.distance_eq
