import GateTetraOptimal

/-!
# Three mutually exclusive events in a two-call ordered experiment
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- F j is a definite answer and R is the inconclusive outcome.
The answer probabilities may depend on the input in an arbitrary way. -/
structure Trial (F : Label → Mat Space) (R : Mat Space) : Prop where
  answer : ∀ j, (F j).PosSemidef
  skip : R.PosSemidef
  ordered : Ordered ((∑ j, F j) + R)

def lost (R : Mat Space) : ℝ :=
  (∑ g, form R (both g) (both g)) / 4

def errors (F : Label → Mat Space) (R : Mat Space) : ℝ :=
  1 - success F - lost R

def threshold : ℝ := (4*b^2-1)/3

variable {F : Label → Mat Space} {R : Mat Space} {r t : ℝ}

lemma add (H K : Mat Space) (x y : Vector) :
    form (H + K) x y = form H x y + form K x y := by
  rw [form,form,form,add_mulVec,dotProduct_add,Complex.add_re]

lemma Trial.correct_nonneg (h : Trial F R) : 0 ≤ success F :=
  div_nonneg (Finset.sum_nonneg fun j _ => form_nonneg (h.answer j) _) (by norm_num)

lemma Trial.lost_nonneg (h : Trial F R) : 0 ≤ lost R :=
  div_nonneg (Finset.sum_nonneg fun _ _ => form_nonneg h.skip _) (by norm_num)

lemma Trial.law (h : Trial F R) (g : Label) :
    (∑ j, form (F j) (both g) (both g)) + form R (both g) (both g) = 1 := by
  rw [← sum_form,← add,h.ordered.normal]

lemma Trial.errors_nonneg (h : Trial F R) : 0 ≤ errors F R := by
  have hp (g : Label) : form (F g) (both g) (both g) + form R (both g) (both g) ≤ 1 :=
    le_trans (add_le_add_left (Finset.single_le_sum
      (fun j _ => form_nonneg (h.answer j) (both g)) (Finset.mem_univ g)) _) (h.law g).le
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun g _ => hp g
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card Label = 4 from rfl,nsmul_eq_mul] at hs
  push_cast at hs
  unfold errors success lost
  linarith only [hs]

lemma count : threshold = 2483117923/171536557923 ∧
    0.01447573597 < threshold ∧ threshold < 0.01447573598 := by
  norm_num [threshold,b,a]

#print axioms Trial.law
#print axioms Trial.errors_nonneg
#print axioms count
end QuantumLearning.GateTetra.Herald
