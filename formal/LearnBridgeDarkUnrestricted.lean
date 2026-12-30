import LearnBridgeDarkPolicy

/-!
# Unrestricted feedback and the two-batch zero-background corollary
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

open Fleet
open Lines.Visible (darkPrice darkPrice_zero fixedBonus fullPrice fullPrice_eq freePrice full_free free_attained)

def Achievable (ι : Type) [Fintype ι] (M G s β ε : ℝ)
    (B : BinaryDevice) (r N : ℕ) :=
  ∃ K : Spectrum ι M → (Model ι M s → ℝ) → ℝ,
    Info.Policy (Hardware ι M G B) (fun g : Model ι M s → ℝ => g) r N K ∧
    ∀ P : Spectrum ι M, Moment P s → K P
      (fun W => mark (ε < Wick.During.distance G P W.val)) ≤ β

def unlimitedPrice (s ε : ℝ) (B : BinaryDevice) :=
  ε^(-(2:ℝ))/B.κ + ε^(-(1+1/s))/B.κ + B.b/B.κ^2 * ε^(-(2+1/s))

theorem explicit_price (s : ℝ) (he : 0 < ε) (B : BinaryDevice) :
    B.κ * unlimitedPrice s ε B = fullPrice s ε B.ρ := by
  have := B.contrast
  rw [fullPrice_eq _ he,unlimitedPrice,BinaryDevice.ρ]
  field_simp

theorem unrestricted_upper (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 ≤ M)
    (hG : 0 < G) (hs : 0 < s) (hb : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ r : ℕ, 2 ≤ r ∧
      ∀ B : BinaryDevice, ∃ N : ℕ, (N:ℝ) ≤ C * unlimitedPrice s ε B ∧
        Achievable ι M G s β ε B r N := by
  obtain ⟨C,hC,hu⟩ := Board.noisy_upper ι hm hG hs hb
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with ε hε he he'
  obtain ⟨r,hr,hh⟩ := free_attained hs he he'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  refine ⟨j+1,hr,fun B => ?_⟩
  obtain ⟨N,K,hN,hk,hp⟩ := hε B j
  refine ⟨N,?_,K,hk,hp⟩
  rw [hh] at hN
  apply le_of_mul_le_mul_left _ B.contrast
  refine (hN.trans (mul_le_mul_of_nonneg_left (full_free s B.rho_nonneg he).2 hC.le)).trans_eq ?_
  rw [← explicit_price s he B]
  ring

theorem no_background_price (s : ℝ) (he : 0 < ε) :
    darkPrice s ε 0 2 ≤ 2 * Bands.price s ε := by
  have hl : extent s ε / ε = ε^(-(1+1/s)) := by
    rw [extent,← Real.rpow_sub_one he.ne']; ring_nf
  rw [darkPrice_zero,hl]
  have hx : fixedBonus s (extent s ε) 2 = 0 := by simp [fixedBonus]
  rw [hx,add_zero,two_mul,Bands.price]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem two_batches (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 ≤ M)
    (hG : 0 < G) (hs : 0 < s) (hb : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ B : BinaryDevice, B.b = 0 →
      ∃ N : ℕ, B.κ * N ≤ C * Bands.price s ε ∧ Achievable ι M G s β ε B 2 N := by
  obtain ⟨C,hC,hu⟩ := Board.noisy_upper ι hm hG hs hb
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with ε hε he
  intro B h
  obtain ⟨N,K,hN,hk,hp⟩ := hε B 1
  refine ⟨N,?_,K,hk,hp⟩
  rw [BinaryDevice.ρ,h,zero_div] at hN
  rw [mul_assoc]
  exact hN.trans (mul_le_mul_of_nonneg_left (no_background_price s he) hC.le)

#print axioms unrestricted_upper
#print axioms two_batches

end Dark
end QuantumLearning.Stationary
