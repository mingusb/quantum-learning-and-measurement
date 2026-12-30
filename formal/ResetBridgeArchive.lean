import ResetBridgeSegment
import FisherSlots
import FisherLaw

/-!
# A laboratory with a retained quantum archive

At each boundary a finite instrument is applied to the old system.
Its outcome chooses the next duration and a fresh normalized block.
The fresh output is in product with the transformed archive on that
instruction. Arbitrary final binary measurements act on both systems.
The signed convention assigns values plus one and minus one.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

def Readout (P : Mat α → ℝ) : Prop :=
  ∃ H K : Mat α, H.PosSemidef ∧ K.PosSemidef ∧ H+K = 1 ∧
    ∀ Z, P Z = rp H Z - rp K Z

variable {P : Mat α → ℝ}

lemma Readout.add (h : Readout P) (X Y : Mat α) : P (X+Y) = P X + P Y := by
  obtain ⟨H,K,_,_,_,h⟩ := h
  rw [h,h,h,rp_add,rp_add]
  ring

lemma Readout.smul (h : Readout P) (t : ℝ) (X : Mat α) : P (t • X) = t * P X := by
  obtain ⟨H,K,_,_,_,h⟩ := h
  rw [h,h,rp_smul,rp_smul,mul_sub]

lemma Readout.sum (h : Readout P) (Z : ι → Mat α) : P (∑ i, Z i) = ∑ i, P (Z i) := by
  obtain ⟨H,K,_,_,_,h⟩ := h
  simp only [h,rp_sum,Finset.sum_sub_distrib]

lemma Readout.bounded (h : Readout P) {Z : Mat α} (hz : Z.PosSemidef) :
    |P Z| ≤ Z.trace.re := by
  obtain ⟨H,K,hh,hk,he,h⟩ := h
  have hp := rp_nonneg hh hz
  have hq := rp_nonneg hk hz
  have ht : rp H Z + rp K Z = Z.trace.re := by
    rw [rp_comm,rp_comm K,← rp_add,he,rp_one]
  rw [h,abs_le]
  constructor <;> linarith

def output (B : Matrix γ (Fin M → n) ℂ) (X : Mat n) : Mat γ :=
  B * copies M X * Bᴴ

def branch (A : Matrix β α ℂ) (B : Matrix γ (Fin M → n) ℂ)
    (X : Mat n) (Z : Mat α) : Mat (β × γ) :=
  (A * Z * Aᴴ) ⊗ₖ output B X

/-- Each instruction has a permitted continuation. Every terminal history
certifies the empty suffix. -/
inductive Plan (V : Submodule ℝ (Mat n)) :
    {α : Type} → [Fintype α] → [DecidableEq α] →
    Set (List ℕ) → (Mat n → Mat α → ℝ) → Prop
  | finish {α : Type} [Fintype α] [DecidableEq α] {L : Set (List ℕ)}
      {P : Mat α → ℝ} (done : [] ∈ L) (meas : Readout P) :
      Plan V L (fun _ => P)
  | next {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty ι]
      {β γ : ι → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
      [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
      {L : Set (List ℕ)} {ℓ : ι → ℕ}
      {A : ∀ i, Matrix (β i) α ℂ} {B : ∀ i, Matrix (γ i) (Fin (ℓ i) → n) ℂ}
      {P : ∀ i, Mat n → Mat (β i × γ i) → ℝ}
      (complete : ∑ i, (A i)ᴴ * A i = 1)
      (positive : ∀ i, 0 < ℓ i)
      (fresh : ∀ i, normalized V ((B i)ᴴ * B i))
      (children : ∀ i, Plan V {l | ℓ i :: l ∈ L} (P i)) :
      Plan V L (fun X Z => ∑ i, P i X (branch (A i) (B i) X Z))

variable {B : Matrix γ (Fin M → n) ℂ}

omit [DecidableEq n] [Fintype γ] [DecidableEq γ] in
lemma output_psd (B : Matrix γ (Fin M → n) ℂ) (hx : X.PosSemidef) :
    (output B X).PosSemidef := (copies_psd M hx).mul_mul_conjTranspose_same B

omit [DecidableEq γ] in
lemma output_trace (hb : normalized V (Bᴴ * B)) (hx : proc V X) :
    (output B X).trace = 1 := by
  rw [output,trace_mul_cycle,hb.copies hx]

omit [Fintype n] [DecidableEq n] [DecidableEq β] [DecidableEq γ] in
lemma pull_branch {Y : Mat γ} (hy : Y.PosSemidef) (A : Matrix β α ℂ)
    {H : Mat (β × γ)} (hh : H.PosSemidef) :
    ∃ F : Mat α, F.PosSemidef ∧ ∀ Z, rp F Z = rp H ((A*Z*Aᴴ) ⊗ₖ Y) := by
  refine pull_effect hh _ ?_ ?_ ?_ ?_
  · intro U W
    rw [Matrix.mul_add,Matrix.add_mul,add_kronecker]
  · intro c U
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_kronecker]
  · intro Z
    rw [conjTranspose_kronecker,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hy.isHermitian.eq,Matrix.mul_assoc]
  · exact fun _ h => (h.mul_mul_conjTranspose_same A).kronecker hy

lemma branch_effect (A : Matrix β α ℂ) (hb : normalized V (Bᴴ*B))
    (hx : proc V X) {P : Mat (β × γ) → ℝ} (hp : Readout P) :
    ∃ H K : Mat α, H.PosSemidef ∧ K.PosSemidef ∧ H+K = Aᴴ*A ∧
      ∀ Z, P (branch A B X Z) = rp H Z - rp K Z := by
  obtain ⟨H,K,hh,hk,he,h⟩ := hp
  obtain ⟨F,hf,hF⟩ := pull_branch (output_psd B hx.1) A hh
  obtain ⟨G,hg,hG⟩ := pull_branch (output_psd B hx.1) A hk
  refine ⟨F,G,hf,hg,rp_ext (fun Z => ?_),fun Z => by rw [h,hF,hG];rfl⟩
  rw [rp_comm,rp_add,rp_comm Z F,rp_comm Z G,hF,hG,rp_comm,rp_comm K,
    ← rp_add,he,rp_one,trace_kronecker,output_trace hb hx,mul_one,trace_mul_cycle]
  rfl

theorem Plan.readout {L : Set (List ℕ)} {P : Mat n → Mat α → ℝ}
    (h : Plan V L P) (hx : proc V X) : Readout (P X) := by
  induction h with
  | finish _ hm => exact hm
  | @next α ι _ _ _ _ β γ _ _ _ _ L ℓ A B P ha _ hb _ ih =>
    choose F G hf hg he hr using fun i => branch_effect (A i) (hb i) hx (ih i)
    refine ⟨_,_,effects_psd hf,effects_psd hg,?_,?_⟩
    · rw [← Finset.sum_add_distrib]
      simp only [he,ha]
    · intro Z
      simp only [hr,Finset.sum_sub_distrib]
      rw [rp_comm (∑ i, F i),rp_sum,rp_comm (∑ i, G i),rp_sum]
      simp only [rp_comm Z]

theorem Plan.permitted {L : Set (List ℕ)} {P : Mat n → Mat α → ℝ}
    (h : Plan V L P) : L.Nonempty := by
  induction h with
  | finish done _ => exact ⟨[],done⟩
  | @next α ι _ _ _ _ β γ _ _ _ _ L ℓ A B P _ _ _ _ ih =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨l,hl⟩ := ih i
    exact ⟨ℓ i :: l,hl⟩

end Archive
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Archive.Plan.readout
