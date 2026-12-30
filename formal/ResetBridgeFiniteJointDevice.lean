import ResetBridgeFiniteJointEffects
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

omit [Nonempty B] [Nonempty P] in
theorem Joint.independent (hf : Joint p F)
    {S : Mat (B × P) → Sq p ℂ} (g : Packing n S)
    (hs : ∀ X, Block.Last.Device X → Physical p (S X)) :
    Independent (measurePacked g hf.1) (Registers.wires (Fin n) (B × P)) := by
  intro X hx
  rw [Tester.event_apply]
  simp_rw [measurePacked_eq]
  rw [← Matrix.trace_sum,← Finset.sum_mul]
  exact hf.2 _ (fun i => (hs _ (hx i)).proc)

omit [Nonempty B] [Nonempty P] in
lemma Joint.law (hf : Joint p F)
    {S : Mat (B × P) → Sq p ℂ} (g : Packing n S) (H : Mat (Half B × P)) :
    jointLaw (measurePacked g hf.1) (Registers.wires (Fin n) (B × P)) H =
      productLaw F (S ((split P (halves B)).base H)) := by
  funext y
  rw [jointLaw,Wires.power,measurePacked_eq]
  rfl

omit [Nonempty B] [DecidableEq B] [Fintype A] [Nonempty A] in
lemma Trimming.hard (h : Trimming p q') {e : history q' ≃ B × T × A}
    (hc : Corresponds pre e) (X : Mat (B × T × A)) (hx : Block.Last.Device X) :
    Physical p ((h.extend ∘ arrange e) X) :=
  h.extend_valid _ ((physical_iff h.coreIn h.coreOut).mpr ((hc _).mp (pre.of_device hx)))

lemma Trimming.hard_iff (h : Trimming p q') {e : history q' ≃ B × T × A}
    (hc : Corresponds pre e) (X : Mat (B × T × A)) (hx : Block.Last.Device X)
    {Y : Sq p ℂ} (hy : Physical p Y) :
    Forecast p ((h.extend ∘ arrange e) X) Y ε ↔
      pre.dist X (arrange e.symm (h.restrict Y)) ≤ 2 * ε := by
  have hp := (physical_iff h.coreIn h.coreOut).mpr ((hc _).mp (pre.of_device hx))
  exact (h.push_iff hp hy).trans (hc.forecast (pre.of_device hx) (h.restrict_valid _ hy))

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.Joint.independent
#print axioms QuantumLearning.Reset.FinitePorts.Joint.law
#print axioms QuantumLearning.Reset.FinitePorts.Trimming.hard
#print axioms QuantumLearning.Reset.FinitePorts.Trimming.hard_iff
