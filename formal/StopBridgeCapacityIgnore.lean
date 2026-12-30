import StopBridgeCapacityCircuit
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
def blank (D A : Type) [Fintype D] [DecidableEq D] [DecidableEq A] : Mat (Entry D A) :=
  (Fintype.card D : ℂ)⁻¹ • 1

theorem blank_positive (D A : Type) [Fintype D] [DecidableEq D] [DecidableEq A] :
    (blank D A).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)

theorem blank_valid [Nonempty D] : Admissible (blank D A) := by
  intro K hk Z
  have ht : K.trace = (Fintype.card D : ℂ) := by
    rw [← foldTrace K,hk.2,Matrix.trace_one]
  rw [blank,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_kronecker,
    ht,smul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem ignore [Nonempty D] (f : Θ → Mat D) (ks : List ℕ) (X : Θ → Mat A)
    (b : Ω) : ∃ P, Plan f Ω ks X P ∧ ∀ y, y ≠ b → ∀ θ, P y θ = 0 := by
  classical
  induction ks generalizing A with
  | nil =>
    let H (y : Ω) := if y = b then blank D A else 0
    have hh (y) : (H y).PosSemidef := by
      unfold H
      split
      · exact blank_positive _ _
      exact .zero
    have hn : Admissible (∑ y, H y) := by
      simpa [H] using (blank_valid (D:=D) (A:=A))
    exact ⟨_,final_effects hh hn,fun y hy θ => by simp [statistics,H,hy,rp]⟩
  | cons k ks ih =>
    obtain ⟨T,hT⟩ := readout_exists (blank_positive D A)
    have hv : Valid (fun _ : Unit => T) := by
      rw [Valid,Fintype.sum_unique,hT]
      exact blank_valid
    obtain ⟨P,hp,he⟩ := ih (evaluated f X T)
    have hh := Plan.step_width (k:=k) hv (fun _ => by simp)
      (fun _ => inferInstance) (Q:=fun _ => P) (fun _ => hp)
    exact ⟨_,hh,fun y hy θ => by simpa [marginal] using he y hy θ⟩

#print axioms blank_positive
#print axioms blank_valid
#print axioms ignore
end Phase.MemorySchedule.Capacity
