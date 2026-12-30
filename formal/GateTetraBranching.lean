import GateTetraMass

/-!
# Positive effects from finite interleavings with a recorded choice of device
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

def announce (g : Answers n) (W : Matrix L (ListSpace n) ℂ) : Panel n :=
  fun z => if z=g then Wᴴ*W else 0

def accumulated {R : Type} [Fintype R] (F : R → Panel n) : Panel n :=
  fun z => ∑ r, F r z

/-- A Kraus record can select the next device and all later laboratory operations.
Each natural number of levels can be enlarged with unused levels. -/
inductive Branch (n : ℕ) : {A : Type} → [Fintype A] → Stage (n:=n) →
    Matrix A (ListSpace n) ℂ → Panel n → Prop where
  | finish {A : Type} [Fintype A] (g : Answers n) (W : Matrix A (ListSpace n) ℂ) :
      Branch n (fun _ => .both) W (announce g W)
  | operate {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A]
      {s : Stage (n:=n)} {W : Matrix A (ListSpace n) ℂ}
      (K : R → Matrix B A ℂ) (hk : ∑ r, (K r)ᴴ*K r = 1) (F : R → Panel n)
      (continuations : ∀ r, Branch n s (K r * W) (F r)) :
      Branch n s W (accumulated F)
  | query {A : Type} [Fintype A] {s : Stage (n:=n)}
      {W : Matrix (D × A) (ListSpace n) ℂ} {E : Panel n}
      (i : Fin n) (k : Bool) (hi : s i = beforeCall k)
      (continuation : Branch n (Function.update s i (afterCall k)) (connect i k W) E) :
      Branch n s W E

lemma branch_positive {s : Stage (n:=n)} {W : Matrix L (ListSpace n) ℂ}
    {E : Panel n} (h : Branch n s W E) (z : Answers n) : (E z).PosSemidef := by
  induction h with
  | finish g W =>
    unfold announce
    split
    · exact Matrix.posSemidef_conjTranspose_mul_self _
    · exact Matrix.PosSemidef.zero
  | operate _ _ _ _ ih =>
    exact Matrix.posSemidef_sum _ (fun r _ => ih r)
  | query _ _ _ _ ih => exact ih


lemma branch_mass {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) {s : Stage (n:=n)}
    {W : Matrix L (ListSpace n) ℂ} {E : Panel n} (tree : Branch n s W E) :
    ((∑ g, E g) * Stream.tensor Z).trace = mass W (logbook Z X s) := by
  induction tree with
  | finish g W =>
    rw [logbook_full,mass_pair]
    simp [announce]
  | @operate A B R _ _ _ _ s W K hk F _ ih =>
    rw [← mass_split W (logbook Z X s) K hk]
    unfold accumulated
    rw [Finset.sum_comm,Matrix.sum_mul,Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => ih i
  | query i k hi _ ih => exact ih.trans (mass_after h _ i k hi _)

end QuantumLearning.GateTetra

#print axioms QuantumLearning.GateTetra.branch_positive
#print axioms QuantumLearning.GateTetra.branch_mass

