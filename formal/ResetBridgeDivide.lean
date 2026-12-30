import ResetBridgeReweight

/-!
# Applying and undoing a strictly positive classical prior
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram
variable {G H P Q : Gram} {p d x : ℝ}


lemma positive_diag (h : 0 < G.link) : 0 < G.a ∧ 0 < G.b ∧ 0 < G.c := by
  have hc : 0 < G.c := pos_of_mul_pos_right h (by norm_num)
  have he := (sq_pos_of_pos hc).trans_le G.bound
  exact ⟨pos_of_mul_pos_left he G.hb,pos_of_mul_pos_right he G.ha,hc⟩

def divide (G : Gram) (hr : G.ClassicalPrior) : Gram :=
  ⟨G.a⁻¹,G.b⁻¹,G.c⁻¹,inv_nonneg.mpr G.ha,inv_nonneg.mpr G.hb,inv_nonneg.mpr G.hc,by
    rw [inv_pow,show G.c^2 = G.a*G.b from hr,mul_inv]⟩

lemma divide_pure (hr : G.ClassicalPrior) : (G.divide hr).ClassicalPrior := by
  change G.c⁻¹^2 = G.a⁻¹ * G.b⁻¹
  rw [inv_pow,show G.c^2 = G.a*G.b from hr,mul_inv]

lemma divide_schur (hr : G.ClassicalPrior) (hx : 0 < G.link) (P : Gram) :
    (G.divide hr).schur (G.schur P) = P := by
  obtain ⟨ha,hb,hc⟩ := positive_diag hx
  exact Gram.ext (inv_mul_cancel_left₀ ha.ne' _) (inv_mul_cancel_left₀ hb.ne' _)
    (inv_mul_cancel_left₀ hc.ne' _)

lemma schur_divide (hr : G.ClassicalPrior) (hx : 0 < G.link) (P : Gram) :
    G.schur ((G.divide hr).schur P) = P := by
  rw [← schur_assoc,schur_comm G,schur_assoc,divide_schur hr hx]

theorem split_undo (hr : G.ClassicalPrior) (hx : 0 < G.link) (h : (G.schur H).Split P Q) :
    ∃ S T, H.Split S T ∧ G.schur S = P ∧ G.schur T = Q := by
  have he := h.schur (G.divide hr)
  rw [divide_schur hr hx] at he
  exact ⟨_,_,he,schur_divide hr hx _,schur_divide hr hx _⟩

lemma ClassicalPrior.schur (h : G.ClassicalPrior) (h' : H.ClassicalPrior) :
    (G.schur H).ClassicalPrior := by
  change (G.c*H.c)^2 = G.a*H.a*(G.b*H.b)
  rw [mul_pow,show G.c^2 = _ from h,show H.c^2 = _ from h']
  ring

theorem step_schur (hr : G.ClassicalPrior) (H : Gram) (γ : Angle) :
    (G.schur H).step γ = G.schur (H.step γ) := by
  refine Gram.ext rfl rfl ?_
  change max 0 (G.c*H.c*γ.k-Real.sqrt (G.a*H.a*(G.b*H.b)-(G.c*H.c)^2)*γ.s) =
    G.c*H.cut γ
  have he : G.a*H.a*(G.b*H.b)-(G.c*H.c)^2 = G.c^2*(H.a*H.b-H.c^2) := by
    rw [mul_pow,show G.c^2 = _ from hr]
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq G.hc,cut,mul_max_of_nonneg _ _ G.hc,mul_zero]
  congr 1
  ring

theorem calls_schur (hr : G.ClassicalPrior) (H : Gram) (γ : Angle) (n : ℕ) :
    (G.schur H).calls γ n = G.schur (H.calls γ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [calls,ih,step_schur hr,calls]

end Gram

namespace Tree

theorem convex_prior (t : Tree) (a : Bool) {G P Q : Gram}
    (hg : G.ClassicalPrior) (hp : P.ClassicalPrior) (hq : Q.ClassicalPrior)
    (hx : 0 < G.link) (ha : G.a = P.a+Q.a) (hb : G.b = P.b+Q.b) :
    t.value a false G ≤ t.value a false P + t.value a false Q := by
  obtain ⟨ha',hb',_⟩ := Gram.positive_diag hx
  let R := G.divide hg
  have hP := (Gram.divide_pure hg).schur hp
  have hQ := (Gram.divide_pure hg).schur hq
  have h₁ : (R.schur P).a+(R.schur Q).a = 1 := by
    change G.a⁻¹*P.a+G.a⁻¹*Q.a = 1
    rw [← mul_add,← ha,inv_mul_cancel₀ ha'.ne']
  have h₂ : (R.schur P).b+(R.schur Q).b = 1 := by
    change G.b⁻¹*P.b+G.b⁻¹*Q.b = 1
    rw [← mul_add,← hb,inv_mul_cancel₀ hb'.ne']
  have hh := t.reweight a G (R.schur P) (R.schur Q) hP hQ h₁ h₂
  rwa [Gram.schur_assoc,Gram.schur_assoc R,Gram.schur_comm P,Gram.schur_comm Q,
    Gram.divide_schur hg hx,Gram.divide_schur hg hx] at hh

end Tree
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gram.split_undo
#print axioms QuantumLearning.GatePair.Gram.calls_schur
#print axioms QuantumLearning.GatePair.Tree.convex_prior
