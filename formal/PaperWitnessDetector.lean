import LearnBridgeLabMinimax

/-! The ideal and noisy experiments have the same accuracy, two field labels,
success threshold 3/4 and two batches. Both require at least one preparation. -/

open Filter Topology

noncomputable section
namespace QuantumLearning.PaperWitness.Detector

open Stationary Stationary.Lab Stationary.Lines.Visible

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def noisy : BinaryDevice :=
  ⟨1/2,1/8,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem contrast : noisy.κ = 1/2 ∧ noisy.ρ = 1/4 := by
  norm_num [noisy,BinaryDevice.ρ]

theorem price {ε : ℝ} (he : 0 < ε) (hu : ε < 1/100) :
    0 < darkPrice 1 ε noisy.ρ 2 := by
  have h : 1 ≤ Bands.extent 1 ε := by
    rw [Bands.extent, inv_one, Real.rpow_neg he.le, Real.rpow_one, one_le_inv₀ he]
    linarith
  have ho := overhead_nonneg noisy.rho_nonneg he.le h 2
  have hL := zero_lt_one.trans_le h
  rw [darkPrice, fixedBonus, ite_eq_right (by norm_num)]
  positivity

theorem two_batches :
    ∃ (ε : ℝ) (n k : ℕ), 0 < ε ∧ ε < 1/100 ∧ 0 < n ∧ 0 < k ∧
      Fitted Bool 2 1 1 ε (3/4) Operational.clean 2 n ∧
      Ideal Bool 2 1 1 ε (3/4) 2 n ∧
      Fitted Bool 2 1 1 ε (3/4) noisy 2 k ∧ Solves Bool 2 1 1 ε (3/4) noisy 2 k := by
  have hm : 0 < (2:ℝ) := by norm_num
  have hg : 0 < (1:ℝ) := by norm_num
  have hp : (1:ℝ)/2 < 3/4 := by norm_num
  have hu : (3:ℝ)/4 < 1 := by norm_num
  obtain ⟨_,_,_,_,hi⟩ := Lab.ideal_minimax Bool hm hg hg hp hu
  obtain ⟨_,_,_,_,hd⟩ := Lab.noisy_minimax Bool hm hg hg hp hu
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1/100 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε,⟨he,hb⟩,⟨⟨n,_,hfn,hn⟩,hl⟩,dd⟩ := (hh.and (hi.and hd)).exists
  obtain ⟨⟨k,_,hfk,hk⟩,hl'⟩ := dd noisy 1
  refine ⟨ε,n,k,he,hb,?_,?_,hfn,hn,hfk,hk⟩
  · by_contra! h
    have q := hl 2 n hn
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at q
    exact (Bands.price_pos 1 he).not_ge q
  by_contra! h
  have q := hl' k hk
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero,mul_zero] at q
  exact (price he hb).not_ge q

#print axioms contrast
#print axioms price
#print axioms two_batches

end QuantumLearning.PaperWitness.Detector
