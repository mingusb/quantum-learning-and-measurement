import ResetBridgeFiniteJointLaw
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
section
omit [Nonempty B] [Nonempty P]

variable {i j : I}

omit [DecidableEq I] in
theorem Independent.at_point (h : Independent t w) (aa : Admissible H)
    (q : Coordinates (Half B × P) κ) :
    AtPoint q (jointLaw t w) H (h.localLaw aa q) where
  base := by
    change t.p (family H aa) w = _
    funext y
    rw [Tester.p,family,Split.model_X]
    rfl
  paths y a z := by
    change t.law (family H aa) w y (q.H a) z = _
    rw [joint_line,jointLaw,Split.base,map_add,← Complex.coe_smul _ (q.H a),map_smul,
      Complex.coe_smul,← add_assoc]
    rfl

theorem Independent.regular (h : Independent t w) (q : Coordinates (Half B × P) κ) :
    Regular q (jointLaw t w) (2 * Fintype.card (Half B × P) * Fintype.card I) where
  smooth := joint_smooth t w
  local_info _ aa := ⟨_,h.at_point aa q,h.fisher aa q⟩

end

omit [Nonempty B] in
theorem Independent.lower (h : Independent t w) (hb : 2 ≤ Fintype.card B)
    (he : 0 < ε) (he' : Block.Lower.scale * ε ≤ 1/2)
    {Y : Ω → Mat (B × P)} (hs : Learns (split P (halves B)) (jointLaw t w) Y ε) :
    (Fintype.card (B × P) : ℝ)^2 <
      18 * Block.Lower.scale^2 * Fintype.card I * ε^2 := by
  have : Nonempty (Half B) := half_nonempty hb
  have hi := operational (h.regular (Coordinates.canonical _)) (doubles P (halves B))
    (dimension P hb) he he' hs
  have hd : 0 < (Fintype.card (Half B × P) : ℝ) := by positivity
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (real_dimension P hb) 2)
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hi]

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.Independent.at_point
#print axioms QuantumLearning.Reset.FinitePorts.Independent.regular
#print axioms QuantumLearning.Reset.FinitePorts.Independent.lower
