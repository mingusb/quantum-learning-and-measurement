import LearnBridgeLineCosts

/-!
# Matched Gaussian rates for bounded coherent receivers
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick
open scoped Classical
open Wick.Readout
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}
open Wick.Readout.Plan

theorem gaussian_lower (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1/2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ (ι : Type) [Fintype ι] (i : ι) (d : Option BinaryDevice) (batches N : ℕ),
        Fits i M s G d ε p batches N → Bands.price s ε ≤ C * (N * access d) := by
  let U := Tuning.fixed M hg
  refine ⟨Packing.basic U s p + 1,add_pos_of_nonneg_of_pos
    (Packing.basic_nonneg _ hm _ _) zero_lt_one,?_⟩
  filter_upwards [packing_exists U hm hs] with ε h
  obtain ⟨J,hJ⟩ := h
  intro ι _ i d batches N hf
  exact (hJ.price_le hf hp).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (mul_nonneg (Nat.cast_nonneg _) (access_pos d).le))

theorem gaussian_minimax (ι : Type) [Fintype ι] [Nonempty ι]
    (hm : 0 < M) (hg : 0 < G) (hs : 0 < s) (hp : 1/2 < p) (hp' : p < 1) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∃ N : ℕ, (N:ℝ) ≤ C * Bands.price s ε ∧
        Achieves (Tuning.fixed M hg) ι s ε (1-p) N) ∧
      (∀ (i : ι) (batches N : ℕ), Fits i M s G none ε p batches N →
        Bands.price s ε ≤ D * N) := by
  obtain ⟨C,hC,hU⟩ := gaussian_rate ι hm.le hg hs (sub_pos.mpr hp')
  obtain ⟨D,hD,hL⟩ := gaussian_lower hm hg hs hp
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hL,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)] with ε h he he'
  exact ⟨hU ε he he',fun i r N hf => by simpa [access] using h ι i none r N hf⟩

#print axioms gaussian_lower
#print axioms gaussian_minimax

end Lines
end QuantumLearning.Stationary
