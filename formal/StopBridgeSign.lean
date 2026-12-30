import StopBridgeMeasured

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Sign
open StopFilter Declared
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (s : Segment E) (a : ℕ → Gate E) (u : (s.fixed a).Controls)

def certain (_ : ℕ) := (1 : ℝ)

theorem last : StopFilter.Last 1 certain 0 := by
  have hq : StopTail.IsLaw 1 certain := by constructor <;> simp [certain]
  refine ⟨hq,by decide,by rw [hq.tail_zero]; norm_num,?_⟩
  intro j hj
  simp [StopTail.tail, Finset.Ico_eq_empty_of_le (show 1 ≤ j from hj)]

def probabilities := (s.fixed a).prob u certain 0 (terminal s a)

theorem law : Law (probabilities s a u) := by
  refine ⟨(s.fixed a).prob_smooth u last (terminal s a),fun x => ?_⟩
  have ht := (s.fixed a).prob_total u last x
  rw [sum_at] at ht
  exact ht

theorem measured : Measured (probabilities s a u) sign ((s.fixed a).gain u certain) 1 := by
  have hr : Block.report certain 0 (terminal s a).val = sign := by
    ext y
    simp [Block.report,Declared.terminal,certain]
  refine ⟨law s a u,?_,?_,fun v => ?_⟩
  · rw [← hr]
    exact (s.fixed a).report_centered u last _
  · have hh := (s.fixed a).report_second u last
    rw [sum_at,hr] at hh
    exact hh
  · have hh := (s.fixed a).report_deriv u last v
    rw [sum_at,hr] at hh
    exact hh

variable {Ω : Type} [Fintype Ω] {T : Layout E} {P : Ω → E → ℝ}
  {Z : Ω → ℝ} {g : E → ℝ} {b : ℝ}

def record (P : Ω → E → ℝ) := (s.fixed a).combine u certain 0 (fun _ => P)

def update {n : ℕ} (Z : Ω → ℝ) (r : ℝ) (z : Block.Labels (fun _ : Fin n => Ω)) :=
  r * sign z.2.1 + Z z.2.2

theorem qubit (hp : QubitTree T P) :
    QubitTree (Layout.fixed s.length s.positive a T) (record s a u P) :=
  .next (b := s.fixed a) (child := fun _ => T) u last (fun _ => hp)

theorem extend (hp : QubitTree T P) (hm : Measured P Z g b) (r : ℝ) :
    Measured (record s a u P) (update Z r)
      (fun v => r * (s.fixed a).gain u certain v + g v) (r^2 + b) := by
  have hh := (measured s a u).pair hm r
  refine ⟨(qubit s a u hp).physical.lawBound.toLaw,?_,?_,fun v => ?_⟩
  · rw [Fintype.sum_sigma,sum_at]
    exact hh.centered
  · rw [second,Fintype.sum_sigma,sum_at]
    exact hh.cost.trans (by rw [mul_one])
  · rw [Fintype.sum_sigma,sum_at]
    exact hh.response v

#print axioms measured
#print axioms qubit
#print axioms extend
end Sign
end QuantumLearning.StopBridge
