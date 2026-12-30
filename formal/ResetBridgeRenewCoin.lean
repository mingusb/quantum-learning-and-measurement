import ResetBridgeRenewClassical
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {r : Mat A → ℝ}
  {depth : ι → ℕ} {H : ∀ i, Mat (Fin (depth i) → A)}
  {l : List ℕ} {ε : ℝ}

def supported (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (r : Mat A → ℝ) :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (U : Mat A → Mat α),
    ∃ P : Bool → Mat A → ℝ, Dyadic.Stopped V id Bool L U P ∧
      ∀ X, proc V X → P true X = (U X).trace.re * r X

def toss (α : Type) [DecidableEq α] (q : ℝ) (i : Bool) :=
  (if i then q else 1 - q) • (1 : Mat α)

omit [Fintype α] in
lemma toss_povm {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) : POVM (toss α q) := by
  refine ⟨fun i => PosSemidef.one.smul ?_,?_⟩
  · split
    · exact hq.1
    · exact sub_nonneg.mpr hq.2
  rw [Fintype.sum_bool]
  change q • (1:Mat α) + (1-q) • (1:Mat α) = _
  rw [← add_smul,add_sub_cancel,one_smul]

omit [Nonempty A] in
lemma supported_finish {q : ℝ} (hl : [] ∈ L) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    supported V L (fun _ => q) := by
  intro α _ _ U
  refine ⟨_,.measure U hl (toss_povm hq),fun X _ => ?_⟩
  change rp (q • (1:Mat α)) (U X) = _
  rw [rp_comm,rp_smul,rp_one,mul_comm]

def stationary (α : Type) [DecidableEq α] : Operation α α :=
  ⟨Unit,inferInstance,fun _ => 1⟩

def branch (α : Type) [DecidableEq α] (q : ℝ) := Records.rescale q (stationary α)

lemma branch_complete (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    Complete (A := fun _ => α) (fun i => branch α (p i)) := by
  have he : (stationary α).pull 1 = 1 := by
    change ∑ _ : Unit, (1:Mat α)ᴴ * 1 * 1 = 1
    simp
  simp only [Complete,branch,Records.rescale_pull (hp _),he,← Finset.sum_smul,ht,one_smul]

lemma branch_trace {q : ℝ} (hq : 0 ≤ q) (U : Mat α) :
    ((branch α q).push U).trace.re = q * U.trace.re := by
  have he : (stationary α).push U = U := by
    change ∑ _ : Unit, (1:Mat α) * U * 1ᴴ = U
    simp
  rw [branch,Records.rescale_push hq,he,trace_smul,Complex.real_smul]
  simp

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.supported_finish
#print axioms QuantumLearning.Reset.Renewal.branch_complete
#print axioms QuantumLearning.Reset.Renewal.branch_trace
