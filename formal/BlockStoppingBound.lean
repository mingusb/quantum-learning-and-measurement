import BlockStoppedCut

/-!
# Information with a within-block stopping decision

For a block with r available labels and random charge L, the classical Fisher
trace is at most 12 √r E[L]. This gives the bounded-block result without
padding a group of several successive blocks.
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

/-- A finite experiment whose stopping decision can depend on its outcomes. -/
structure BlockRun (Ω I : Type*) (B P M : Type u) [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P] [Fintype M] [DecidableEq M] where
  order : Ω → OrderOf I
  readout : Readout Ω I B P
  live : Ω → Finset I
  init : Mat M
  positive : 0 ≤ init
  unit : Matrix.trace init = 1
  circuit : Stopped order readout live univ univ (fun _ => init)

def Trial.full (r : Trial Ω I B P M) : BlockRun Ω I B P M where
  order := r.order
  readout := r.readout
  live _ := univ
  init := r.init
  positive := r.positive
  unit := r.unit
  circuit := r.circuit.stopped

namespace BlockRun

variable (r : BlockRun Ω I B P M) (H : Mat (Half B × P)) (ha : Admissible H)
  (q : Coordinates (Half B × P) κ)

def test : Tester Ω I (Mat (Joint I B P)) := (r.circuit.representation r.positive).choose

theorem test_order : r.test.order = r.order :=
  (r.circuit.representation r.positive).choose_spec.1

theorem test_eq (y : Ω) (x : Input I B P) :
    r.test.effect y (tensor univ x) = r.readout y x :=
  (r.circuit.representation r.positive).choose_spec.2 y x

theorem normalized_at {X : Mat (B × P)} (hx : Device X) :
    ∑ y, r.test.effect y ((wires I (B × P)).power X) = 1 := by
  simp only [Wires.power, packed, test_eq]
  exact (r.circuit.tail (fun _ _ => hx)).trans r.unit

theorem normalized : r.test.Normalized (family H ha) (wires I (B × P)) :=
  r.normalized_at (family_device H ha)

theorem centered (a : κ) :
    ∑ y, r.test.p (family H ha) (wires I (B × P)) y *
      Tester.component (r.normalized H ha) y (q.H a) = 0 := by
  let w := wires I (B × P)
  let f := fun x => ∑ y, r.test.law (family H ha) w y (q.H a) x
  have h := HasDerivAt.fun_sum (u := univ) fun y _ =>
    Tester.law_deriv (r.normalized H ha) y (q.H a)
  have hn : f =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := by
    apply (line_near ha (q.self a)).mono
    intro x hx
    have he := congrArg Complex.re (r.normalized_at hx)
    simp only [f, Tester.law, family, Split.model_X]
    rw [Complex.re_sum, Complex.one_re] at he
    exact he
  exact h.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hn)

def experiment : Experiment κ Ω where
  p := r.test.p (family H ha) (wires I (B × P))
  path y a := r.test.law (family H ha) (wires I (B × P)) y (q.H a)
  increment y a := Tester.component (r.normalized H ha) y (q.H a)
  nonneg := r.test.p_nonneg _ _
  total := Tester.p_sum (r.normalized H ha)
  base _ _ := Tester.law_zero _ _ _ _ _
  gradient _ _ := Tester.law_deriv (r.normalized H ha) _ _
  centered := r.centered H ha q

theorem law (y : Ω) (a : κ) (x : ℝ) :
    (r.experiment H ha q).path y a x = (r.readout y fun _ => line H (q.H a) x).re := by
  simp only [experiment, Tester.law, family, Split.model_X, Wires.power, packed, test_eq]
  rfl

theorem p (y : Ω) :
    (r.experiment H ha q).p y = (r.readout y fun _ => (split P (halves B)).base H).re := by
  simp only [experiment, Tester.p, family, Split.model_X, Wires.power, packed, test_eq]
  rfl

theorem info_expected :
    (r.experiment H ha q).info ≤ 12 * Real.sqrt (Fintype.card I) *
      Active.cost (r.experiment H ha q).p r.live := by
  have hs (G) : traceOut ((family H ha).signed G) = 0 := traceOut_signed (halves B) G
  exact Active.fisher_le q (r.normalized H ha) (r.circuit.ignore r.test_eq hs)
    (r.circuit.marked_zeros r.test_eq r.test_order hs (family_device H ha))

include ha in
/-- The expected cost statement in terms of the probability paths computed
by the stopped circuit itself. -/
theorem fisher_expected :
    let p := fun y => (r.readout y fun _ => (split P (halves B)).base H).re
    (∑ y, ∑ a, (deriv (fun x => (r.readout y fun _ => line H (q.H a) x).re) 0) ^ 2 / p y) ≤
      12 * Real.sqrt (Fintype.card I) * ∑ y, p y * (r.live y).card := by
  have h := r.info_expected H ha q
  unfold Experiment.info Active.cost at h
  simp_rw [r.p H ha q, show (r.experiment H ha q).path = fun y a x =>
    (r.readout y fun _ => line H (q.H a) x).re from funext fun y => funext fun a =>
      funext (r.law H ha q y a)] at h
  exact h

end BlockRun
end Last

#print axioms Last.BlockRun.centered
#print axioms Last.BlockRun.fisher_expected

end QuantumLearning.Block

