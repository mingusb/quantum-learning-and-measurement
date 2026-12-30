import PaperAuditJointScalar
import ResetBridgeCovariance

/-!
# One lottery preserves the full mean and Jacobian, at a covariance cost of nine times the rank
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Phase _root_.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open StopBridge Reset.Precision
variable {ι : Type} {p h r : ℕ} {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : (Fin p → ℝ) → ∀ i, Mat (n i)} {D : ∀ i, (Fin p → ℝ) →L[ℝ] Mat (n i)}
variable {Ω : Type} [Fintype Ω] {A : Ω → Type} [∀ w, Fintype (A w)]
    [DecidableEq ι] {slots : Ω → Finset ι} {H : ∀ w, A w → Mat (Row n (slots w))}

variable [Nonempty Ω] [∀ i, Nonempty (n i)]
/-- Full Loewner comparison, not a family of separately chosen scalar
experiments. The input processes need not agree at the operating point. -/
theorem vector (ha : Test slots S H)
    (hv : ∀ i, traceless (S i)) (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)
    {Y : Fin h → (Σ w, A w) → ℝ} {μ : Fin h → ℝ} {G : Matrix (Fin h) (Fin p) ℝ}
    {V : Matrix (Fin h) (Fin h) ℝ}
    (hy : Joint (transcript slots H f) Y μ G V) (hr : G.rank = r) (hr' : 0 < r) :
    ∃ (R : Type) (_ : Fintype R) (Q : R → (Fin p → ℝ) → ℝ)
        (Z : Fin h → R → ℝ) (W : Matrix (Fin h) (Fin h) ℝ),
      Randomized (Prepared slots S f D) r R Q ∧ StopBridge.Law Q ∧ Joint Q Z μ G W ∧
      W ≤ (9 * (r : ℝ)) • V :=
  (simultaneous ha hv hp hf).vector hy hr hr'

#print axioms vector
end QuantumLearning.Several
