import ResetBridgeFiniteJointDerivative
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open Finset
variable {B P κ Ω I D T A : Type}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D]
  {n : ℕ} {ε η : ℝ}
  {H : Mat (Half B × P)} {ha : Admissible H}
  {t : Block.Tester Ω I (Mat D)} {w : Wires I (B × P) (Mat D)}
  {q : Coordinates (Half B × P) κ}
open QuantumLearning.CombFactor
variable {p q' : List Port} {pre : Earlier T}
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {e : history p ≃ B × T × A}
variable {F : Ω → Mat (Fin n → history p)}
omit [Nonempty B] [Nonempty P]
variable {S : Mat (B × P) → Sq p ℂ} {G : Mat (Half B × P)}

open MeasureTheory
variable {Y : Type} [MeasurableSpace Y]

def JointMeasure.fisherDensity (J : JointMeasure p n Y)
    (S : Mat (B × P) → Sq p ℂ) (H : Mat (Half B × P))
    (q : Coordinates (Half B × P) κ) (y : Y) : ℝ :=
  let E := J.traced.density y
  ∑ i, (deriv (fun z =>
    _root_.Phase.rp E (_root_.Phase.copies n (S (line H (q.H i) z)))) 0)^2 /
    _root_.Phase.rp E (_root_.Phase.copies n (S ((split P (halves B)).base H)))

theorem JointMeasure.unrestricted (J : JointMeasure p n Y)
    (g : Packing n S) (hs : ∀ X, Block.Last.Device X → Physical p (S X))
    (aa : Admissible H) (q : Coordinates (Half B × P) κ) :
    Integrable (J.fisherDensity S H q) J.traced.reference ∧
      (∫ y, J.fisherDensity S H q y ∂J.traced.reference) ≤
        4 * n * Fintype.card (B × P) := by
  have hx := (hs _ (valid (halves B) _ aa)).proc.1
  let Z := fun i => deriv (fun z => _root_.Phase.copies n (S (line H (q.H i) z))) 0
  have hu := J.fisher_trace (G := Z) (_root_.Phase.copies_psd n hx)
    (by positivity : 0 ≤ (2:ℝ) * Fintype.card (Half B × P) * n)
    (fun _ _ hf => hf.directions g hs aa q)
  have he : J.fisherDensity S H q =
      fun y => scoreTerm (_root_.Phase.copies n (S ((split P (halves B)).base H)))
        Z (J.traced.density y) := by
    funext y
    simp only [fisherDensity,directional g,scoreTerm,Z]
  rw [he]
  exact ⟨hu.1,hu.2.trans (full_bound P B n)⟩

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.JointMeasure.unrestricted
