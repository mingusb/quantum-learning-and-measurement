import ResetBridgePanelsP

/-!
# The classical upper certificate for equal priors
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


lemma prior_coordinates : Tree.prior.Represents 1 0 1 := by
  norm_num [Tree.prior,Gram.fresh,Gram.scale,Gram.Represents,Gram.link,Gram.bias,Gram.mass]

theorem classical : exam.value false false Tree.prior ≤ 8728995/10000000 := by
  have hb := (usable readyP (f := firstPlane) List.mem_cons_self).1
  refine (boundP.delay hb pulse 23 Tree.prior).trans_eq ?_
  rw [Face.fee_eq _ prior_coordinates,Face.amount,Face.pull,firstPlane,Cost.val]
  simp only [Q.add_val,Q.mul_val,Q.zero,k_value (by decide : 23 ≤ 86)]
  have he : limit.val = 8728995/10000000 := by norm_num [limit,eightPlaces,Q.val]
  rw [he]
  ring

end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.classical
