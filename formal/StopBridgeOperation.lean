import StopBridgeRelayCall
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}


namespace Operation

def effect (M : I → Matrix C B ℂ) := ∑ i, (M i)ᴴ * M i

def pass (M : I → Matrix C B ℂ) (P : Mat B) := ∑ i, push (M i) P

omit [DecidableEq B] [DecidableEq C] [Fintype B] in
theorem effect_pos (M : I → Matrix C B ℂ) : (effect M).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem pass_pos (M : I → Matrix C B ℂ) (hp : P.PosSemidef) : (pass M P).PosSemidef :=
  posSemidef_sum _ fun _ _ => push_psd _ hp

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem linear (M : I → Matrix C B ℂ) : IsLinearMap ℝ (pass M) :=
  total (F := fun i => push (M i)) (fun _ => linear_push _)

omit [DecidableEq B] [DecidableEq C] in
theorem trace_pass (M : I → Matrix C B ℂ) (P : Mat B) :
    (pass M P).trace = (effect M * P).trace := by
  rw [pass,Matrix.trace_sum,effect,Matrix.sum_mul,Matrix.trace_sum]
  exact sum_congr rfl fun _ _ => trace_mul_cycle _ _ _

omit [DecidableEq B] [DecidableEq C] [Fintype B] in
theorem weighted_effect (M : I → Matrix C B ℂ) {w : ℝ} (hw : 0 ≤ w) :
    effect (fun i => √w • M i) = w • effect M := by
  simp only [effect,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt hw,Finset.smul_sum]

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem weighted_push (A : Matrix C B ℂ) (P : Mat B) {w : ℝ} (hw : 0 ≤ w) :
    push (√w • A) P = w • push A P := by
  simp only [push,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt hw]

omit [DecidableEq B] [DecidableEq C] [Fintype C] [Fintype D] [DecidableEq D] in
theorem resolved (M : I → Matrix C B ℂ) (P : Mat B) {G : Reply D C n}
    (hg : Form G) (K : Fin n → Mat (D × D)) {w : ℝ} (hw : 0 ≤ w) :
    (∑ i, G (push (√w • M i) P) K) = w • G (pass M P) K := by
  let H := IsLinearMap.mk' _ (hg.linear K)
  change (∑ i, H (push (√w • M i) P)) = w • H (pass M P)
  simp only [pass,weighted_push _ _ hw,map_sum,map_smul,Finset.smul_sum]

#print axioms trace_pass
#print axioms weighted_effect
#print axioms resolved
end Operation
end Cuts
end Phase.Certification.Integrated
