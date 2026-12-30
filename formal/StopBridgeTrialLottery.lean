import StopBridgeTrialMean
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

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {F₀ : Samples D → Matrix D A ℂ}


def bitCost (k t : ℕ) := ((t-1:ℕ):ℝ) * bits (k+1)

theorem bitCost_nonneg (k t : ℕ) : 0 ≤ bitCost k t :=
  mul_nonneg (Nat.cast_nonneg _) (bits_nonneg (k+1))

theorem fixed_trial [Nonempty D] (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1)
    (hk : Fintype.card A = k) (hs : ((t-1:ℕ):ℝ) * k ≤ S) (hq : bitCost k t ≤ Q)
    (i : A) (j : Fin t) : Trial (k+1) k S Q t (test r₀ V₀ i (j.val+1)) := by
  have hm : (j.val:ℝ) ≤ ((t-1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have h := coherent_start hr hv hk i j.val
  have he := h.raise le_rfl
    ((mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg k)).trans hs)
    ((mul_le_mul_of_nonneg_right hm (bits_nonneg (k+1))).trans hq) j.isLt
  exact he.trial ((by positivity : (0:ℝ) ≤ ((t-1:ℕ):ℝ) * k).trans hs)
    ((bitCost_nonneg k t).trans hq) (launch_state i).1 (launch_state i).2 (fun _ _ => rfl)

theorem timed_trial [Nonempty D] [Nonempty A] (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1)
    (hk : Fintype.card A = k) (ht : 0 < t) (hs : ((t-1:ℕ):ℝ) * k ≤ S) (hq : bitCost k t ≤ Q) :
    Trial (k+1) k S Q t (fun J => 1 - timeMean (blockMatrix J r₀ V₀) t) := by
  have h₀ : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have hS := (by positivity : (0:ℝ) ≤ ((t-1:ℕ):ℝ) * k).trans hs
  have hQ := (bitCost_nonneg k t).trans hq
  have hf (j : Fin t) := Trial.uniform hS hQ (G := fun i => test r₀ V₀ i (j.val+1))
    (fun i => fixed_trial hr hv hk hs hq i j)
  exact (Trial.uniform hS hQ hf).congr (fun _ hj => test_average hr hv ht hj)

theorem block_trial [Nonempty D] [Nonempty A] (hr : ‖r₀‖ = 1) (hw : ∀ s, (F₀ s)ᴴ * F₀ s = 1)
    (hk : Fintype.card A = k) (ht : 0 < t) (hs : ((t-1:ℕ):ℝ) * k ≤ S) (hq : bitCost k t ≤ Q) :
    Trial (k+1) k S Q t (fun J => 1 - blockReject F₀ r₀ t J) := by
  have hS := (by positivity : (0:ℝ) ≤ ((t-1:ℕ):ℝ) * k).trans hs
  have hQ := (bitCost_nonneg k t).trans hq
  have hf s := timed_trial hr (hw s) hk ht hs hq
  exact (Trial.uniform hS hQ hf).congr (fun J _ =>
    average_sub (fun s => timeMean (blockMatrix J r₀ (F₀ s)) t))

#print axioms fixed_trial
#print axioms timed_trial
#print axioms block_trial
end Build
end Cuts
end Phase.Certification.Integrated
