import StopBridgeKnownPaths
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




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}


def noise (T : Mat D) (ε : ℝ) (J : Mat (D × D)) :=
  Channel J ∧ ε ≤ echoHalfDiamond J (choiOp T)

def gates (T : Mat D) (ε : ℝ) (J : Mat (D × D)) :=
  ∃ V : Mat D, (Vᴴ * V = 1 ∧ ε ≤ echoHalfDiamond (choiOp V) (choiOp T)) ∧ J = choiOp V

structure Reduction (T W V : Mat D) (A B : Mat (D × D) → Prop) : Prop where
  valid : Vᴴ * V = 1
  target : channelTarget V (choiOp T) = choiOp W
  fault : ∀ J, A J → B (channelTarget V J)

structure Pair (T : Mat D) (A B : Mat (D × D) → Prop) : Prop where
  forward : Reduction T 1 Tᴴ A B
  backward : Reduction 1 T T B A

theorem adjoint (ht : Tᴴ * T = 1) : (Tᴴ)ᴴ * Tᴴ = 1 := by
  rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp ht]

theorem noise_pair (ht : Tᴴ * T = 1) (ε : ℝ) : Pair T (noise T ε) (ChannelFault D ε) where
  forward := by
    refine ⟨adjoint ht,by rw [compose_single,ht],fun J hJ => ?_⟩
    obtain ⟨hc,_,hd⟩ := known_target hJ.1 ht
    exact ⟨hc,hJ.2.trans_eq hd.symm⟩
  backward := by
    refine ⟨ht,by rw [compose_single,Matrix.mul_one],fun J hJ => ?_⟩
    obtain ⟨hc,_,hd⟩ := known_converse hJ.1 ht
    exact ⟨hc,hJ.2.trans_eq hd.symm⟩

theorem Reduction.unitary (h : Reduction T W V (noise T ε) (noise W ε)) :
    Reduction T W V (gates T ε) (gates W ε) := by
  refine ⟨h.valid,h.target,?_⟩
  rintro J ⟨U,hu,rfl⟩
  have hh := (h.fault _ ⟨unitary_channel U hu.1,hu.2⟩).2
  rw [compose_single] at hh
  refine ⟨V * U,⟨?_,hh⟩,compose_single _ _⟩
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,h.valid,Matrix.one_mul,hu.1]

theorem gates_pair (ht : Tᴴ * T = 1) (ε : ℝ) : Pair T (gates T ε) (UnitFault D ε) :=
  ⟨Reduction.unitary (noise_pair ht ε).forward,Reduction.unitary (noise_pair ht ε).backward⟩

#print axioms noise_pair
#print axioms Reduction.unitary
#print axioms gates_pair
end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
