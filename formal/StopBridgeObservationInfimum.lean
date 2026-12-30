import StopBridgeObservationThreshold
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

open Cuts Cuts.Build
open Cuts.Sequential.Loop
variable {T : Mat D} {A₀ : Mat (D × D) → Prop} {perfect : Bool} {ε η : ℝ}
  {F : Bool → Mat (Slots n D)} {G : Mat (D × D) → ℝ}

open Known.Minimax

def complete (T : Mat D) (n : ℕ) (G : Mat (D × D) → ℝ) :=
  Realizes n G ∧ G (choiOp T) = 1

def minimax (T : Mat D) (A : Mat (D × D) → Prop) (n : ℕ) :=
  sInf (Known.Minimax.worst A (complete T n))

theorem minimax_eq (ht : Tᴴ * T = 1) (hp : Physical A₀) (ha : ∃ J, A₀ J) (n : ℕ) :
    minimax T A₀ n = sInf (Known.risk T A₀ n) := by
  rw [minimax,← risk_eq ht hp]
  have hf : risk T A₀ n = feasible A₀ (complete T n) := by
    ext η
    simp only [risk,feasible,complete,Set.mem_ofPred_eq,and_assoc]
  rw [hf]
  apply (Known.Minimax.equality ha ?_).symm
  rintro G ⟨hG,hT⟩ J hJ
  obtain ⟨F,hF,h⟩ := realizes_iff.mp hG
  rw [h _ (hp _ hJ)]
  exact joint_bounded hp (T:=T) (n:=n) (fun J => rp (F true) (copies n J))
    ⟨F,hF,(h _ (unitary_channel T ht)).symm.trans hT,fun _ => rfl⟩ J hJ

theorem noise_eq (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D) (he : ε ≤ 1) (n : ℕ) :
    minimax T (Known.noise T ε) n = sInf (Known.risk T (Known.noise T ε) n) := by
  obtain ⟨J,hJ⟩ := witness ht hd he
  exact minimax_eq ht (fun _ h => h.1) ⟨J,gate_noise hJ⟩ n

theorem gates_eq (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D) (he : ε ≤ 1) (n : ℕ) :
    minimax T (Known.gates T ε) n = sInf (Known.risk T (Known.gates T ε) n) :=
  minimax_eq ht (fun _ h => (gate_noise h).1) (witness ht hd he) n

#print axioms minimax_eq
#print axioms noise_eq
#print axioms gates_eq
end Observations
end Phase.Certification.Integrated
