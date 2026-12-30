import ResetBridgeSample

/-!
# Propagating affine certificates through deterministic intervals
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


namespace Face
variable {f g : Face}


lemma pull_fee (f : Face) (G : Gram) (γ : Angle) (n : ℕ) :
    f.fee (G.schur (Gram.fresh.calls γ n)) = (f.pull (γ.ks n)).fee G := by
  have h : G.Represents G.mass G.bias G.link := ⟨rfl,rfl,rfl⟩
  rw [f.fee_eq (h.fresh γ n)]
  unfold pull fee amount
  simp only [mul_assoc]

theorem Bound.delay (h : f.Bound t) (hf : 0 ≤ f.B) (γ : Angle) (n : ℕ) :
    (f.pull (γ.ks n)).Bound (Tree.delay γ n t) := by
  cases n with
  | zero =>
    rw [Tree.delay,Angle.ks_zero]
    simpa only [pull,mul_one] using h
  | succ n =>
    intro G
    obtain ⟨P,hP,he⟩ := Tree.delay_step γ n t false false G
    rw [he,← fee_sum _ hP]
    apply Finset.sum_le_sum
    intro i _
    refine (h _).trans ?_
    rw [pull_fee]
    exact erasure (mul_nonneg hf (γ.ks_nonneg _)) _

lemma pull_mul (f : Face) (x y : ℝ) : (f.pull x).pull y = f.pull (y*x) := by
  simp only [pull]
  congr 1
  ring

theorem Bound.series (h : f.Bound t) (hf : 0 ≤ f.B) (γ : Angle) (l : List ℕ) :
    (f.pull (Tree.product γ l)).Bound (Tree.series γ l t) := by
  induction l with
  | nil => simpa [Tree.product,Tree.series,pull] using h
  | cons n l ih =>
    have hh := ih.delay (mul_nonneg hf (Tree.product_range γ l).1) γ n
    rw [pull_mul] at hh
    exact hh

lemma pull_sum {k : ℝ} (h : G.Split P Q) :
    (f.pull k).fee G = f.A*(P.mass+Q.mass)-f.B*k*G.link-f.E*(P.bias+Q.bias) := by
  rw [fee,amount,(Gram.split_iff.mp h).1,(Gram.split_iff.mp h).2.1]
  rfl

end Face
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Face.Bound.delay
#print axioms QuantumLearning.GatePair.Gap.Face.Bound.series
