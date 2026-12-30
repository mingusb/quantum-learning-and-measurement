import ParityGateMass

/-!
# Finite decision trees with a recorded port order for every pair
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Phase _root_.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker InnerProductSpace
set_option maxRecDepth 12000
set_option maxHeartbeats 3400000

variable {n : ℕ} {L : Type} [Fintype L]

abbrev Answer (n : ℕ) := Order n × Bool

def announce (g : Answer n) (W : Matrix L (ListSpace n) ℂ) : Panel n :=
  fun z => if z=g then Wᴴ*W else 0

def accumulated {R : Type} [Fintype R] (F : R → Panel n) : Panel n :=
  fun z => ∑ r, F r z

def remember (d : Order n) (i : Fin n) (k side : Bool) :=
  if k then d else Function.update d i side

/-- The branch may select which pair to advance, how to read its first port
and how to transform every quantum memory retained from other pairs. -/
inductive Branch (n : ℕ) : {A : Type} → [Fintype A] → Stage (n:=n) → Order n →
    Matrix A (ListSpace n) ℂ → Panel n → Prop where
  | finish {A : Type} [Fintype A] (d : Order n) (g : Bool) (W : Matrix A (ListSpace n) ℂ) :
      Branch n (fun _ => .both) d W (announce (d,g) W)
  | operate {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A]
      {s : Stage (n:=n)} {d : Order n} {W : Matrix A (ListSpace n) ℂ}
      (K : R → Matrix B A ℂ) (hk : ∑ r, (K r)ᴴ*K r = 1) (F : R → Panel n)
      (continuations : ∀ r, Branch n s d (K r * W) (F r)) :
      Branch n s d W (accumulated F)
  | query {A : Type} [Fintype A] {s : Stage (n:=n)} {d : Order n}
      {W : Matrix (D × A) (ListSpace n) ℂ} {E : Panel n}
      (i : Fin n) (k side : Bool) (hi : s i = beforeCall k)
      (continuation : Branch n (Function.update s i (afterCall k)) (remember d i k side)
        (connect i k W) E) :
      Branch n s d W E

lemma branch_positive {s : Stage (n:=n)} {d : Order n} {W : Matrix L (ListSpace n) ℂ}
    {E : Panel n} (h : Branch n s d W E) (z : Answer n) : (E z).PosSemidef := by
  induction h with
  | finish d g W =>
    unfold announce
    split
    · exact Matrix.posSemidef_conjTranspose_mul_self _
    · exact Matrix.PosSemidef.zero
  | operate _ _ _ _ ih =>
    exact Matrix.posSemidef_sum _ (fun r _ => ih r)
  | query _ _ _ _ _ ih => exact ih

def rootWire (n : ℕ) : Matrix Unit (ListSpace n) ℂ :=
  Matrix.of fun _ j => if j = (fun _ => ((0,0),(0,0))) then 1 else 0

def interleaved (E : Panel n) := Branch n (fun _ => .fresh) (fun _ => false) (rootWire n) E

lemma mass_start (c : ℂ) (Z : Fin n → Mat Space) (X : Fin n → Mat Port) :
    mass (rootWire n) (logbook c Z X (fun _ => .fresh)) = c^n := by
  simp [mass,Matrix.trace,Matrix.mul_apply,rootWire,logbook_empty]

end QuantumLearning.SwitchParity

#print axioms QuantumLearning.SwitchParity.branch_positive
#print axioms QuantumLearning.SwitchParity.mass_start
