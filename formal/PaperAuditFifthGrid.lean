import PaperAuditFifthTarget
import PaperAuditFifthNetwork

/-!
# Finding and decoding the best of the word-angle programs
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

open WordFamily _root_.Phase.Stream

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}

/-- Results of one linear objective per angle per sequence. -/
def Maximizes (slots : Ω → Finset ι) (S : Stream.Spaces n) (X Y : ∀ i, Mat (n i))
    (w : Ω) (j : Fin 32) (u : ℝ) (W : ∀ i : slots w, Mat (n i)) : Prop :=
  Ray (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) u W ∧
  ∀ v (k : Fin 32) r Z, Ray (onWord (slots v) S) (onWord (slots v) X)
    (onWord (slots v) Y) r Z →
    binaryObjective (onWord (slots v) X) (onWord (slots v) Y) (root32 k) Z ≤
      binaryObjective (onWord (slots w) X) (onWord (slots w) Y) (root32 j) W

variable [∀ i, Nonempty (n i)] [Fintype Ω] [Nonempty Ω]

theorem optimum_exists (slots : Ω → Finset ι)
    (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    ∃ w j u W, Maximizes slots S X Y w j u W := by
  choose r U hU hm using fun (v : Ω) (k : Fin 32) =>
    Ray.attained (V := onWord (slots v) S) (X := onWord (slots v) X) (Y := onWord (slots v) Y)
      (fun i => hv i) (fun i => hx i) (fun i => hy i) (root32 k)
  let score (p : Ω × Fin 32) := binaryObjective (onWord (slots p.1) X)
    (onWord (slots p.1) Y) (root32 p.2) (U p.1 p.2)
  obtain ⟨⟨w,j⟩,_,h⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  refine ⟨w,j,r w j,U w j,hU w j,?_⟩
  intro v k r' Z hz
  exact (hm v k r' Z hz).trans (h (v,k) (Finset.mem_univ _))

variable {w : Ω} {j : Fin 32} {u : ℝ} {W : ∀ i : slots w, Mat (n i)}

omit [∀ i, Nonempty (n i)] [Fintype Ω] [Nonempty Ω] in
theorem projected_max (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    (h : Maximizes slots S X Y w j u W)
    (v : Ω) (k : Fin 32) (Z : ∀ i : slots v, Mat (n i)) (hz : ∀ i : slots v, cross (S i) (Z i)) :
    projection (onWord (slots v) X) (onWord (slots v) Y) (root32 k) Z ≤
      projection (onWord (slots w) X) (onWord (slots w) Y) (root32 j) (u⁻¹ • W) := by
  have hm := h.2 v k _ _ (Ray.of_cross (fun i => hx i) (fun i => hy i) hz)
  rw [objective_at_scale] at hm
  conv_rhs => rw [← objective_at_scale, ← h.1.recover.2, smul_inv_smul₀ h.1.positive.ne']
  exact hm

#print axioms optimum_exists
#print axioms projected_max
end QuantumLearning.Fifth
