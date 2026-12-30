import ResetBridgeRecordPrices
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}
open scoped ENNReal

variable {T : Type} [MeasurableSpace T] {p : Mat n → Measure T} {d : T → Model V}

structure Rates (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (R : ℕ) (ε ξ w : ℝ) : Prop where
  attained : sInf (costs V L R ε ξ) ∈ costs V L R ε ξ
  classical : sInf (classicalCosts V L R ε ξ) ∈ classicalCosts V L R ε ξ
  lower : lowerFactor ξ * w / ε^2 ≤ sInf (classicalCosts V L R ε ξ)
  middle : sInf (classicalCosts V L R ε ξ) ≤ sInf (costs V L R ε ξ)
  finite : sInf (costs V L R ε ξ) ≤ minimax V L R ε ξ
  upper : (minimax V L R ε ξ:ℝ) ≤ upperFactor V ξ * w / ε^2

omit [Nonempty n] in
theorem rates_of_sharp (h : Sharp V L R ε ξ w) (he : 0 < ε)
    (hc : ∀ N ∈ classicalCosts V L R ε ξ, (1-2*ξ)^2 * w ≤ 8192 * N * ε^2) :
    Rates V L R ε ξ w := by
  have hf := budgets_subset h.achieved
  have hm := Nat.sInf_mem (Set.nonempty_of_mem hf)
  have ht := classical_subset hm
  have hp := Nat.sInf_mem (Set.nonempty_of_mem ht)
  exact ⟨hm,hp,lower_scale he (hc _ hp),Nat.sInf_le ht,Nat.sInf_le hf,h.upper⟩

theorem list_rate {F : ℝ → Mat n} (h : Rotor V F) (hv : traceless V)
    (hl : ∀ i ∈ l, 0 < i) (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/512)
    (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    Rates V {l} R ε ξ (weight R l) := by
  refine rates_of_sharp (h.list_rate hv hl hr he he' hξ hξ') he ?_
  intro N hn
  have ht := required hn h (Set.mem_singleton l) hr he he' hξ'.le
  linarith only [ht,show 0 ≤ (N:ℝ)*ε^2 by positivity]

theorem fixed_rate {F : ℝ → Mat n} (h : Rotor V F) (hv : traceless V)
    (hk : 0 < k) (hm : k ≤ m) (hr : 0 < R)
    (he : 0 < ε) (he' : ε ≤ 1/512) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    Rates V (capped m k) R ε ξ (m * max 1 ((k:ℝ)/R)) := by
  refine rates_of_sharp (h.fixed_rate hv hk hm hr he he' hξ hξ') he ?_
  intro N hn
  obtain ⟨l,hl,hw⟩ := fixed_lower R hk hm
  have hu := required hn h hl hr he he' hξ'.le
  linarith only [hu,mul_le_mul_of_nonneg_left hw (sq_nonneg (1-2*ξ))]

theorem state_rate (hn : 1 < Fintype.card n) (hm : ∀ l ∈ L, l.sum ≤ m)
    (hl : ∃ l ∈ L, l.sum = m) (hr : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/32)
    (hξ : 0 < ξ) (hξ' : ξ < 1/2) : Rates (states n) L R ε ξ m := by
  refine rates_of_sharp (states_rate hn hm hl hr he he' hξ hξ') he ?_
  intro N hN
  obtain ⟨A,B,hf⟩ := state_flag hn
  obtain ⟨l,hl,rfl⟩ := hl
  have ht := first_price hN hf hl he he' hξ'.le
  linarith only [ht,show 0 ≤ (N:ℝ)*ε^2 by positivity]

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.rates_of_sharp
#print axioms QuantumLearning.Reset.Reuse.Records.list_rate
#print axioms QuantumLearning.Reset.Reuse.Records.fixed_rate
#print axioms QuantumLearning.Reset.Reuse.Records.state_rate
