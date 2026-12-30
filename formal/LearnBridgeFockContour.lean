import LearnBridgeFockPairings
import LearnBridgeDysonWick

/-!
# Vacuum moments equal the contour Wick sum for the given spectrum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)
open Wick
variable {ι : Type} [Fintype ι] {M G : ℝ}
    (P : Spectrum ι M) (R : Receiver ι H G)

def sample (s : Stamp ι) : P.Space :=
  match s.label with
  | none => 0
  | some a => P.field a.2 s.date

theorem sample_link (a b : Slot ι) (t s : ℝ) :
    link (sample P) (atTime a t) (atTime b s) = bond P a b (t,s) := by
  simp only [link,bond]
  change (if atTime a t ≤ atTime b s then inner ℂ (P.field a.2 t) (P.field b.2 s)
    else inner ℂ (P.field b.2 s) (P.field a.2 t)) = _
  rw [P.field_pair,P.field_pair]

theorem sample_chain (u : Labels ι n) (t : Row ℝ (2*n)) :
    chain (sample P) n (fun i => atTime (u i) (t i)) = bonds P n u t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,bonds,sample_link]
    exact congrArg (_ * ·) (ih _ _)

theorem vacuum_wick (u : Labels ι n) (t : Row ℝ (2*n)) (hk : 2*n ≤ k) :
    moment (sample P) k (stamps u t) = wick P u t := by
  rw [stamps,wick_moment (sample P) _ hk,wick]
  refine congrArg (_ * ·) (sum_congr rfl fun σ _ => ?_)
  exact sample_chain P (u ∘ σ) (t ∘ σ)

theorem vacuum_odd (u : Row (Slot ι) (2*n+1)) (t : Row ℝ (2*n+1)) (hk : 2*n+1 ≤ k) :
    moment (sample P) k (stamps u t) = 0 :=
  odd_moment (n := n) _ (by simp [stamps]) (by simpa [stamps] using hk)

#print axioms vacuum_wick
#print axioms vacuum_odd

end Boson
end QuantumLearning.Stationary
