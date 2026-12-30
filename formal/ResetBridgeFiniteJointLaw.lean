import ResetBridgeFiniteCross
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open Finset
variable {B P κ Ω I D T A : Type}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D]
  {n : ℕ} {ε η : ℝ}
  {H : Mat (Half B × P)} {ha : Admissible H}
  {t : Block.Tester Ω I (Mat D)} {w : Wires I (B × P) (Mat D)}
  {q : Coordinates (Half B × P) κ}
omit [Nonempty B] [Nonempty P]

variable {i j : I}

omit [DecidableEq I]

def jointLaw (t : Block.Tester Ω I (Mat D)) (w : Wires I (B × P) (Mat D))
    (H : Mat (Half B × P)) (y : Ω) : ℝ :=
  (t.effect y (w.power ((split P (halves B)).base H))).re

omit [Fintype Ω] in
lemma joint_smooth (t : Block.Tester Ω I (Mat D)) (w : Wires I (B × P) (Mat D)) (y : Ω) :
    ContDiff ℝ 1 (fun H => jointLaw t w H y) := by
  let F := LinearMap.toContinuousLinearMap ((t.effect y).toLinearMap.restrictScalars ℝ)
  exact Complex.reCLM.contDiff.comp (F.contDiff.comp
    (w.power_smooth.comp (split P (halves B)).base_smooth))

omit [Fintype Ω] in
lemma joint_line (t : Block.Tester Ω I (Mat D)) (w : Wires I (B × P) (Mat D))
    (aa : Admissible H) (y : Ω) (G : Mat (Half B × P)) (z : ℝ) :
    t.law (family H aa) w y G z =
      (t.effect y (w.power (line H G z))).re := by
  rw [Tester.law,family,Split.model_X]
  rfl

lemma Independent.centered (h : Independent t w) (aa : Admissible H)
    (G : Mat (Half B × P)) (hg : IsSelfAdjoint G) :
    ∑ y, t.p (family H aa) w y * Tester.component (h.total aa) y G = 0 := by
  have hd := HasDerivAt.fun_sum (u := univ) fun y _ => Tester.law_deriv (h.total aa) y G
  have hn : (fun z => ∑ y, t.law (family H aa) w y G z) =ᶠ[𝓝 0] (fun _ => (1:ℝ)) := by
    apply (line_near aa hg).mono
    intro z hz
    simp_rw [joint_line]
    simpa only [Wires.power,Tester.event_apply, Complex.re_sum, Complex.one_re] using
      congrArg Complex.re (h (fun _ => line H G z) (fun _ => hz))
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hn)

def Independent.localLaw (h : Independent t w) (aa : Admissible H)
    (q : Coordinates (Half B × P) κ) : Experiment κ Ω where
  p := t.p (family H aa) w
  path y a := t.law (family H aa) w y (q.H a)
  increment y a := Tester.component (h.total aa) y (q.H a)
  nonneg := t.p_nonneg _ _
  total := Tester.p_sum (h.total aa)
  base _ _ := Tester.law_zero _ _ _ _ _
  gradient y a := Tester.law_deriv (h.total aa) y (q.H a)
  centered a := h.centered aa _ (q.self a)

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.joint_smooth
#print axioms QuantumLearning.Reset.FinitePorts.joint_line
#print axioms QuantumLearning.Reset.FinitePorts.Independent.centered
#print axioms QuantumLearning.Reset.FinitePorts.Independent.localLaw
