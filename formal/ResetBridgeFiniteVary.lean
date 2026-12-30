import ResetBridgeFiniteExplicit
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

omit [Nonempty B] [Nonempty P]

theorem constant_tangent (l : Mat (B × P) →ₗ[ℂ] ℂ) {c : ℂ}
    (hl : ∀ X, Device X → l X = c)
    (Y : Mat (Half B × P)) (hy : IsSelfAdjoint Y) :
    l ((split P (halves B)).signed Y) = 0 := by
  let r : ℝ := (2 * (‖Y‖+1))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hs : Admissible (r • Y) := by
    refine ⟨IsSelfAdjoint.smul (star_trivial _) hy, ?_⟩
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    unfold r
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have h := hl _ (valid (halves B) _ hs)
  rw [Split.base,map_add,hl _ device_one,add_eq_left,← Complex.coe_smul r Y,
    map_smul,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem tangent_complex (l : Mat (B × P) →ₗ[ℂ] ℂ) {c : ℂ}
    (hl : ∀ X, Device X → l X = c)
    (Y : Mat (Half B × P)) : l ((split P (halves B)).signed Y) = 0 := by
  let q := Coordinates.canonical (Half B × P)
  rw [← q.resolution Y,map_sum,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_smul,map_smul,constant_tangent l hl _ (q.self i),smul_zero]

def Independent (t : Block.Tester Ω I (Mat D)) (w : Wires I (B × P) (Mat D)) : Prop :=
  ∀ X, (∀ i, Device (X i)) → t.event univ (w.pack univ X) = 1

omit [DecidableEq I] in
lemma Independent.total (h : Independent t w) (aa : Admissible H) :
    t.Normalized (family H aa) w :=
  h (fun _ => (family H aa).X) (fun _ => family_device _ _)

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.constant_tangent
#print axioms QuantumLearning.Reset.FinitePorts.tangent_complex
#print axioms QuantumLearning.Reset.FinitePorts.Independent.total
