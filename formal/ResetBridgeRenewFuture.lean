import ResetBridgeRenewArchive
import ResetBridgeReuseStateBound
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}

def Future (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (P : Ω → Mat A → ℝ) :=
  Dyadic.Feasible V id L P

omit [Nonempty A] in
lemma normal {U : Mat A → Mat α} (h : Dyadic.Stopped V id Ω L U P)
    (hx : proc V X) (hu : (U X).PosSemidef) :
    (∀ y, 0 ≤ P y X) ∧ ∑ y, P y X = (U X).trace.re := by
  induction h with
  | @measure α _ _ _ U H _ hh =>
    refine ⟨fun y => rp_nonneg (hh.positive y) hu,?_⟩
    simp only [rp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,hh.total,one_mul]
  | @process α ι _ _ _ B _ _ C S U P hc _ ih =>
    have hp := fun i => ih i ((C i).push_psd hu)
    refine ⟨fun y => Finset.sum_nonneg fun i _ => (hp i).1 y,?_⟩
    simp only [marginal]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ => (hp i).2).trans
      (hc.mass_preserved (fun _ => U X) 0)
  | @step α ι _ _ _ B _ _ depth C S U P hc _ _ ih =>
    have hp := fun i => ih i (hu.kronecker ((C i).push_psd (copies_psd _ hx.1)))
    refine ⟨fun y => Finset.sum_nonneg fun i _ => (hp i).1 y,?_⟩
    simp only [marginal]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ => (hp i).2).trans ?_
    have he : ∑ i, (Dyadic.output depth C id i X).trace = 1 :=
      hc (fun _ => X) (fun _ => hx)
    simp only [trace_kronecker,← Complex.re_sum,← Finset.mul_sum,he,_root_.mul_one]

omit [Nonempty A] in
theorem Future.law (h : Future V L P) (hx : proc V X) :
    (∀ y, 0 ≤ P y X) ∧ ∑ y, P y X = 1 := by
  obtain ⟨_,_,_,_,hu,ht,hP⟩ := h
  obtain ⟨hp,he⟩ := normal hP hx hu
  exact ⟨hp,he.trans (congrArg Complex.re ht)⟩

omit [Nonempty A] in
lemma Future.prob (h : Future V L P) (hx : proc V X)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    expect P d X ∈ Set.Icc 0 1 := by
  obtain ⟨hp,he⟩ := h.law hx
  exact ⟨Finset.sum_nonneg fun y _ => mul_nonneg (hd y).1 (hp y),
    (Finset.sum_le_sum fun y _ => mul_le_of_le_one_left (hp y) (hd y).2).trans_eq he⟩

omit [Nonempty A] in
theorem Future.trivial (h : Future V L P) (hx : proc V X) (hy : proc V Y)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) : |expect P d Y - expect P d X| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := h.prob hx hd
  obtain ⟨h₃,h₄⟩ := h.prob hy hd
  exact abs_le.mpr ⟨by linarith only [h₂,h₃],by linarith only [h₁,h₄]⟩

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.normal
#print axioms QuantumLearning.Reset.Renewal.Future.law
#print axioms QuantumLearning.Reset.Renewal.Future.trivial
