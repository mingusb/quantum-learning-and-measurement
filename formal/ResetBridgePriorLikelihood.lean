import ResetBridgePriorParts
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

def likelihood (q : Coordinates d κ) (p : Mat d → Ω → ℝ) (y : Ω) (x : κ → ℝ) :=
  p (coord q x) y

theorem likelihood_smooth (hp : Regular q p L) (y : Ω) :
    ContDiff ℝ 1 (likelihood q p y) := (hp.smooth y).comp (coord q).contDiff

theorem likelihood_part (hp : Regular q p L) (he : AtPoint q p (coord q x) e)
    (i : κ) (y : Ω) :
    part (likelihood q p y) x i = e.p y * e.increment y i := by
  have hd : HasFDerivAt (fun M => p M y) (dp p (coord q x) y) (coord q x) :=
    ((hp.smooth y).differentiable one_ne_zero _).hasFDerivAt
  have hu := (hd.comp x (coord q).hasFDerivAt).fderiv
  unfold part
  rw [show fderiv ℝ (likelihood q p y) x = _ from hu,ContinuousLinearMap.comp_apply]
  change dp p (coord q x) y ((1/Real.sqrt 2 : ℝ) • assemble q (Pi.single i 1)) = _
  rw [assemble_single,map_smul,smul_eq_mul,he.coord y (hp.smooth y)]
  have ht : 0 < Real.sqrt 2 := by positivity
  field_simp

theorem joint_factor (hp : Regular q p L) (he : AtPoint q p (coord q x) e)
    (s : Split D d) (h : ℝ) (i : κ) (y : Ω) :
    scoreMass s q h (likelihood q p y) i x =
      amp s q h x * e.p y * (2 * grad s q h x i + amp s q h x * e.increment y i) := by
  rw [scoreMass,likelihood_part hp he,likelihood,← he.base]
  ring

theorem joint_total [Nonempty D] (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1/2) (hp : Regular q p L)
    (x : κ → ℝ) :
    (∑ y, amp s q h x ^ 2 * likelihood q p y x) = amp s q h x ^ 2 := by
  by_cases hx : amp s q h x = 0
  · simp [hx]
  obtain ⟨e,he,_⟩ := hp.local_info _ (support hs hh hr hx)
  simp only [likelihood,← he.base,← Finset.mul_sum,e.total,mul_one]

end QuantumLearning.Reset.CosinePrior

#print axioms QuantumLearning.Reset.CosinePrior.likelihood_part
#print axioms QuantumLearning.Reset.CosinePrior.joint_factor
#print axioms QuantumLearning.Reset.CosinePrior.joint_total
