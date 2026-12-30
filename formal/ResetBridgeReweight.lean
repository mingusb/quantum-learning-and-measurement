import ResetBridgeSymmetry

/-!
# Changing the two prior weights while replaying every instrument
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram
variable {G H P Q : Gram} {p d x : ℝ}


lemma schur_comm (G H : Gram) : G.schur H = H.schur G :=
  Gram.ext (mul_comm ..) (mul_comm ..) (mul_comm ..)

lemma schur_assoc (G H P : Gram) : (G.schur H).schur P = G.schur (H.schur P) :=
  Gram.ext (mul_assoc ..) (mul_assoc ..) (mul_assoc ..)

lemma keep_schur (G H : Gram) (h : G.ClassicalPrior) (a : Bool) :
    (G.schur H).keep a = G.schur (H.keep a) := by
  cases a
  · refine Gram.ext rfl rfl ?_
    change Real.sqrt (G.a*H.a*(G.b*H.b)) = G.c*Real.sqrt (H.a*H.b)
    have he : G.a*H.a*(G.b*H.b) = G.c^2*(H.a*H.b) := by
      rw [show G.c^2 = G.a*G.b from h]
      ring
    rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq G.hc]
  · rfl

lemma Parts.schur {ι : Type} [Fintype ι] {R : ι → Gram} (h : G.Parts R) (H : Gram) :
    (H.schur G).Parts (fun i => H.schur (R i)) := by
  constructor <;> simp only [Gram.schur,h.left,h.right,h.cross,Finset.mul_sum]

lemma Split.schur (h : G.Split P Q) (H : Gram) :
    (H.schur G).Split (H.schur P) (H.schur Q) := by
  constructor <;> simp only [Gram.schur,h.left,h.right,h.cross,mul_add]

lemma bias_score (G : Gram) : |G.bias| ≤ G.score 1 := by
  rw [score_link,one_mul]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs];linarith only [G.cone])

lemma Split.decision (h : G.Split P Q) : P.bias-Q.bias ≤ G.score 1 := by
  have he := h.bool.relaxed.contrast zero_le_one (le_refl (1:ℝ))
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at he
  exact (show P.bias-Q.bias ≤ Q.score 1+P.score 1 by
    linarith only [(abs_le.mp P.bias_score).2,(abs_le.mp Q.bias_score).1]).trans he

theorem reweight_terminal (G P Q : Gram) (ha : P.a+Q.a=1) (hb : P.b+Q.b=1) :
    G.score 1 ≤ (P.schur G).score 1 + (Q.schur G).score 1 := by
  obtain ⟨A,B,h,_,_,he,_⟩ := G.balanced
  have hh (X : Gram) : (P.schur X).bias+(Q.schur X).bias = X.bias := by
    unfold bias
    simp only [schur]
    linarith only [congrArg (· * X.a) ha,congrArg (· * X.b) hb]
  have he' : A.bias-B.bias = G.score 1 := by unfold bias;linarith only [he]
  linarith only [he',hh A,hh B,(h.schur P).decision,(h.schur Q).decision]

end Gram

namespace Tree

theorem reweight (t : Tree) (a : Bool) (G P Q : Gram)
    (hp : P.ClassicalPrior) (hq : Q.ClassicalPrior)
    (ha : P.a+Q.a=1) (hb : P.b+Q.b=1) :
    t.value a false G ≤ t.value a false (P.schur G) + t.value a false (Q.schur G) := by
  induction t generalizing G with
  | done => simpa only [terminal] using G.reweight_terminal P Q ha hb
  | node m next ih =>
    obtain ⟨R,p,hR,hp',he⟩ := recursion m next a false G
    rw [he]
    refine le_trans ?_ (add_le_add
      (finite_labels (next := next) (a := a) (hR.schur P) hp')
      (finite_labels (next := next) (a := a) (hR.schur Q) hp'))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [after,after,after,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [Gram.keep_schur P _ hp,Gram.keep_schur Q _ hq,Gram.schur_assoc,Gram.schur_assoc Q]
    exact ih j _

end Tree
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gram.reweight_terminal
#print axioms QuantumLearning.GatePair.Tree.reweight
