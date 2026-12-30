import StopBridgeSector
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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

open QuantumLearning.Reset.Reuse
variable {t₀ : Set Ω}


namespace Sector

variable (M : Sector Ω B C)

def density := M.exists_density.choose

theorem integrable : Integrable M.density M.mass := M.exists_density.choose_spec.1

theorem measurable : StronglyMeasurable M.density := M.exists_density.choose_spec.2.1

theorem positive_density (x : Ω) : (M.density x).PosSemidef :=
  M.exists_density.choose_spec.2.2.1 x

theorem recover (ht : MeasurableSet t₀) :
    (∫ x in t₀, M.density x ∂M.mass) = M.op t₀ :=
  M.exists_density.choose_spec.2.2.2 _ ht

def kraus (x : Ω) : C × B → Matrix C B ℂ := (Records.factor (M.density x)).op

theorem op_eq (x : Ω) :
    effect (M.kraus x) = Records.back (1:Mat C) (M.density x) := by
  rw [← Records.factor_back (M.positive_density x)]
  simp only [QuantumLearning.StopBridge.Operation.pull,Matrix.mul_one]
  rfl

theorem pass_eq (x : Ω) (P : Mat B) :
    pass (M.kraus x) P = Records.forward P (M.density x) :=
  Records.factor_forward (M.positive_density x) _

theorem effect_integrable : Integrable (fun x => effect (M.kraus x)) M.mass := by
  simp only [M.op_eq]
  exact (Records.back (α := B) (1:Mat C)).toContinuousLinearMap.integrable_comp M.integrable

theorem output_integrable (P : Mat B) :
    Integrable (fun x => pass (M.kraus x) P) M.mass := by
  simp only [M.pass_eq]
  exact (Records.forward (β := C) P).toContinuousLinearMap.integrable_comp M.integrable

theorem effect_event (ht : MeasurableSet t₀) :
    (∫ x in t₀, effect (M.kraus x) ∂M.mass) = traceOut (M.op t₀) := by
  let L := (Records.back (α := B) (1:Mat C)).toContinuousLinearMap
  simp only [M.op_eq,← Records.factor_effect (M.positive _ ht),
    Records.factor_back (M.positive _ ht)]
  have h := L.integral_comp_comm (M.integrable.integrableOn (s := t₀))
  rw [M.recover ht] at h
  exact h

theorem output_event (ht : MeasurableSet t₀) (P : Mat B) :
    (∫ x in t₀, pass (M.kraus x) P ∂M.mass) = Records.forward P (M.op t₀) := by
  let L := (Records.forward (β := C) P).toContinuousLinearMap
  simp only [M.pass_eq]
  have h := L.integral_comp_comm (M.integrable.integrableOn (s := t₀))
  rw [M.recover ht] at h
  exact h

#print axioms effect_event
#print axioms output_event
end Sector
end Cuts
end Phase.Certification.Integrated
