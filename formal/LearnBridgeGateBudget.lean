import LearnBridgeGateSchedule

/-!
# Eligibility and actual rounded charges of every prescribed stage
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum
open scoped Classical
variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0:ℝ) 1} {U V : Feature ι}
variable {N L i i₀ : ℕ}

structure Valid (B : BinaryDevice) (t h x : ℝ) (N : ℕ) (steps : Fin (L+1) → ℕ) : Prop where
  trim : Trim x N L
  available : ∀ i, Budget B h t (rung x L i.val) (i.val+1) (steps i)
  fee : ∀ i, steps i * B.κ ≤
    32 * (request B t 0 (rung x L i.val) (i.val+1) + Real.log x * surcharge t h)

theorem valid (B : BinaryDevice) (ht : 0 < t) (ht' : t ≤ 1) (hh : 0 ≤ h)
    (hl : Trim x N L) : Valid B t h x N (orders B t h x L) := by
  have h1 (i : Fin (L+1)) : 1 ≤ (i.val:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have h2 (i : Fin (L+1)) :
      1 ≤ 8 * allocation B t h x L i.val :=
    (request_one B ht ht' hh (h1 i) (hl.adapt.linear (Nat.le_of_lt_succ i.isLt))).trans
      (allocation_lower B ht hh hl (Nat.le_of_lt_succ i.isLt))
  refine ⟨hl,fun i => ?_,fun i => ?_⟩
  · have hi := Nat.le_of_lt_succ i.isLt
    refine proposal ht le_rfl hh (h1 i) (hl.adapt.linear hi) ?_
    exact (allocation_lower B ht hh hl hi).trans
      ((Nat.le_ceil _).trans (Original.effective B _))
  have hm : 1 ≤ effective B t h x L i.val := (h2 i).trans (Nat.le_ceil _)
  have hu : effective B t h x L i.val < 8 * allocation B t h x L i.val + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans (h2 i))
  refine (taps_le B hm).trans ?_
  linarith [h2 i,allocation_upper B (h := h) ht hl i.val]

theorem exact_band (B : BinaryDevice) (hd : Cover s δ J) (hℓ : ℓ ≤ J) (N : ℕ) :
    ∃ L, Valid B (Project.quota s δ J ℓ) (Project.height s ℓ) (2 * size ℓ) N
      (orders B (Project.quota s δ J ℓ) (Project.height s ℓ) (2 * size ℓ) L) := by
  obtain ⟨L,hL⟩ := trim (by linarith [size_one ℓ] : 2 ≤ 2 * size ℓ) N
  exact ⟨L,valid B (Project.quota_pos _ hd.accuracy _ _)
    ((Project.quota_le hd.positive hd.accuracy hℓ).trans hd.small) (Project.height_nn _ _) hL⟩

#print axioms exact_band

end Gate
end Dark
end QuantumLearning.Stationary
