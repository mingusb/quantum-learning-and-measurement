import BlockCircuit
import BlockChain

/-!
# One block, with a direct likelihood defined by the laboratory calculation

The experiment data and centering of the score are derived. The trace bound
therefore assumes neither a representation by effects nor user-provided
score or centering identities.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u

namespace Last

open Registers

variable {I Ω : Type*} [Fintype I] [DecidableEq I]
  {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  [Fintype Ω] [Nonempty B] [Nonempty P]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

open scoped Topology

/-- An experiment with an actual normalized positive input state. -/
structure Trial (Ω I : Type*) (B P M : Type u) [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P] [Fintype M] [DecidableEq M] where
  order : Ω → OrderOf I
  readout : Readout Ω I B P
  init : Mat M
  positive : 0 ≤ init
  unit : Matrix.trace init = 1
  circuit : Circuit order readout univ univ (fun _ => init)

/-- Coordinate path in local Choi space. -/
def line (H G : Mat (Half B × P)) (x : ℝ) : Mat (B × P) :=
  (split P (halves B)).base H + (x / Real.sqrt 2) • (split P (halves B)).signed G

omit [Nonempty B] [Nonempty P] in
theorem line_near {H G : Mat (Half B × P)} (ha : Admissible H) (hg : IsSelfAdjoint G) :
    ∀ᶠ x : ℝ in 𝓝 0, Device (line H G x) := by
  let s := split P (halves B)
  let U : ℝ → Mat (Half B × P) := fun x => H + (x / Real.sqrt 2) • G
  have hc : ContinuousAt (fun x => ‖U x‖) 0 := by unfold U; fun_prop
  have he : ∀ᶠ x in 𝓝 0, ‖U x‖ < 1 := hc.eventually_lt continuousAt_const
    (by simpa [U] using ha.2.trans_lt (show (1 : ℝ) / 2 < 1 by norm_num))
  apply he.mono
  intro x hx
  have hu : IsSelfAdjoint (U x) := ha.1.add (IsSelfAdjoint.smul (star_trivial _) hg)
  have hline : line H G x = 1 + s.signed (U x) := by
    change 1 + s.signed H + _ = _
    rw [add_assoc, show U x = _ from rfl, map_add, ← Complex.coe_smul _ G, map_smul,
      Complex.coe_smul]
  rw [hline]
  have hself : IsSelfAdjoint (s.signed (U x)) := by
    unfold IsSelfAdjoint
    rw [s.adjoint, hu.star_eq]
  have hnorm := (s.signed_norm (U x)).trans hx.le
  have hle : algebraMap ℝ (Mat (B × P)) ‖s.signed (U x)‖ ≤ 1 := by
    simpa only [map_one] using algebraMap_mono (Mat (B × P)) hnorm
  refine ⟨neg_le_iff_add_nonneg'.mp ((neg_le_neg hle).trans
    (IsSelfAdjoint.neg_algebraMap_norm_le_self _ hself)), ?_⟩
  rw [traceOut_add, traceOut_signed, add_zero, traceOut_one]

namespace Trial

variable (r : Trial Ω I B P M) (H : Mat (Half B × P)) (ha : Admissible H)
  (q : Coordinates (Half B × P) κ)

def test : Tester Ω I (Mat (Joint I B P)) :=
  (r.circuit.representation r.positive).choose

theorem test_eq (y : Ω) (x : Input I B P) :
    r.test.effect y (tensor univ x) = r.readout y x :=
  (r.circuit.representation r.positive).choose_spec.2.1 y x

theorem feedback :
    r.test.Flow (wires I (B × P)) Device Matrix.trace univ univ (fun _ => r.init) :=
  (r.circuit.representation r.positive).choose_spec.2.2

theorem normalized : r.test.Normalized (family H ha) (wires I (B × P)) :=
  r.feedback.normalized r.unit (family_device H ha)

theorem product_normalized (X : Input I B P) (hx : ∀ i, Device (X i)) :
    ∑ y, r.readout y X = 1 := by
  have h := (r.feedback.tail (x := X) (.inl hx) (fun i _ => hx i)).trans r.unit
  simpa only [Tester.event_apply, packed, test_eq] using h

def prob (y : Ω) : ℝ :=
  (r.readout y fun _ => (split P (halves B)).base H).re

def likelihood (y : Ω) (a : κ) (x : ℝ) : ℝ :=
  (r.readout y fun _ => line H (q.H a) x).re

include ha in
theorem p_eq (y : Ω) : r.prob H y = r.test.p (family H ha) (wires I (B × P)) y := by
  rw [prob, Tester.p, Wires.power, packed, test_eq, family, Split.model_X]
  rfl

include ha in
theorem likelihood_eq (y : Ω) (a : κ) :
    r.likelihood H q y a = r.test.law (family H ha) (wires I (B × P)) y (q.H a) := by
  funext x
  rw [likelihood, Tester.law, Wires.power, packed, test_eq, family, Split.model_X]
  rfl

def slope (y : Ω) (a : κ) : ℝ := Tester.component (r.normalized H ha) y (q.H a)

theorem gradient (y : Ω) (a : κ) :
    HasDerivAt (r.likelihood H q y a) (r.prob H y * r.slope H ha q y a) 0 := by
  rw [r.p_eq H ha, r.likelihood_eq H ha]
  exact Tester.law_deriv (r.normalized H ha) _ _

theorem centered (a : κ) : ∑ y, r.prob H y * r.slope H ha q y a = 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun y _ => r.gradient H ha q y a
  have hn : (fun x => ∑ y, r.likelihood H q y a x) =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := by
    apply (line_near ha (q.self a)).mono
    intro x hx
    simpa only [likelihood, Complex.re_sum, Complex.one_re] using
      congrArg Complex.re (r.product_normalized (fun _ => line H (q.H a) x) (fun _ => hx))
  exact h.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hn)

def experiment : Experiment κ Ω where
  p := r.prob H
  path := r.likelihood H q
  increment := r.slope H ha q
  nonneg y := by rw [r.p_eq H ha]; exact Tester.p_nonneg _ _ _ _
  total := by simp only [r.p_eq H ha]; exact Tester.p_sum (r.normalized H ha)
  base y a := by rw [r.likelihood_eq H ha, Tester.law_zero, r.p_eq H ha]
  gradient := r.gradient H ha q
  centered := r.centered H ha q

include ha in
/-- Direct Fisher trace bound, defined using the output of the circuit. -/
theorem fisher_bound :
    (∑ y, ∑ a, (deriv (r.likelihood H q y a) 0) ^ 2 / r.prob H y) ≤
      12 * (Fintype.card I : ℝ) * Real.sqrt (Fintype.card I) := by
  simp only [r.p_eq H ha, r.likelihood_eq H ha]
  exact limitedFI r.feedback r.unit H ha q

theorem info_bound : (r.experiment H ha q).info ≤
    12 * (Fintype.card I : ℝ) * Real.sqrt (Fintype.card I) := r.fisher_bound H ha q

end Trial
end Last

#print axioms Last.Trial.product_normalized
#print axioms Last.Trial.centered
#print axioms Last.Trial.fisher_bound

end QuantumLearning.Block

