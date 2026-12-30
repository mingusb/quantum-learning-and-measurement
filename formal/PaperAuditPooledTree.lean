import PaperAuditPooledScore

/-!
# One budget shared by adaptive queries to all the devices
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q : ℕ} {C : Mat (Answers n)} {p : Law n}

def mix (p r : Law n) : Law n := (1-fault) • p + fault • r

/-- A tree of recorded choices. The register C carries overlaps of the
unnormalized states for each possible list. An instrument can split the
Gram matrix in any positive way. A call uses one qutrit, whose joint
state with the unknown list is B. Even the flag saying whether the
call was corrupt is available to the next choice. The only resource
counter is the maximum remaining depth q of calls on each branch. -/
inductive Tree (n : ℕ) : ℕ → Mat (Answers n) → Law n → Prop
  | stop {q : ℕ} {C : Mat (Answers n)} (hc : C.PosSemidef) (g : Answers n) :
      Tree n q C (announce C g)
  | record {q : ℕ} {J : Type} [Fintype J] {A : J → Mat (Answers n)}
      {p : J → Law n} (h : ∀ j, Tree n q (A j) (p j)) :
      Tree n q (∑ j, A j) (∑ j, p j)
  | call {q : ℕ} (i : Fin n) {B : Mat (Answers n × D)} {X : Mat (Answers n)}
      {p r : Law n} (hb : B.PosSemidef) (hx : X.PosSemidef) (hs : Same i (reduce B) X)
      (ok : Tree n q (delivered (address i) B) p) (bad : Tree n q X r) :
      Tree n (q+1) (reduce B) (mix p r)

lemma average_sum {J : Type} [Fintype J] (p : J → Law n) (f : ℕ → ℝ) :
    average (∑ j, p j) f = ∑ j, average (p j) f := by
  simp only [average,Finset.sum_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

lemma average_mix (p r : Law n) (f : ℕ → ℝ) :
    average (mix p r) f = (1-fault)*average p f + fault*average r f := by
  simp only [average,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum,mul_left_comm (f _)]

lemma bank_sum {J : Type} [Fintype J] (K : Fin n → ℕ) (A : J → Mat (Answers n)) :
    bank K (∑ j, A j) = ∑ j, bank K (A j) := by
  simp only [bank,rp,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]

lemma Tree.nonnegative (h : Tree n q C p) : ∀ g x, 0 ≤ p g x := by
  induction h with
  | stop hc j =>
    intro g x
    rw [announce]
    split
    · exact (Complex.nonneg_iff.mp (hc.diag_nonneg (i:=x))).1
    exact le_rfl
  | record _ ih =>
    intro g x
    rw [Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => ih j g x
  | call _ _ _ _ _ _ ih jk =>
    intro g x
    exact add_nonneg (mul_nonneg (show 0 ≤ 1-fault by norm_num [fault]) (ih g x))
      (mul_nonneg (show 0 ≤ fault by norm_num [fault]) (jk g x))

#print axioms average_sum
#print axioms average_mix
#print axioms bank_sum
#print axioms Tree.nonnegative
end QuantumLearning.GateTetra.Pooled
