import DustCapture

/-!
# Enclosures for conditional changes in the captured fraction
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000


variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

theorem const_integral (r a : ℝ) : IntegrableOn (fun _ => a) (impact r) :=
  integrableOn_const (disk_finite (Subset.refl _))

theorem weighted_bounds (hm : MeasurableSet s) (hs : s ⊆ impact r)
    (hd : IntegrableOn d (impact r)) {a b : ℝ} (h : ∀ z ∈ s, d z ∈ Icc a b) :
    a * fraction r s ≤ weighted r s d ∧ weighted r s d ≤ b * fraction r s := by
  have ha := (const_integral r a).mono_set hs
  have hb := (const_integral r b).mono_set hs
  have ht := hd.mono_set hs
  rw [← weighted_const,← weighted_const]
  exact ⟨div_le_div_of_nonneg_right (setIntegral_mono_on ha ht hm fun z hz => (h z hz).1)
    measureReal_nonneg,div_le_div_of_nonneg_right
      (setIntegral_mono_on ht hb hm fun z hz => (h z hz).2) measureReal_nonneg⟩

theorem uniform_bounds (hr : 0 < r) (hc : IntegrableOn c (impact r))
    (hd : IntegrableOn d (impact r)) {a b : ℝ} (h : ∀ z ∈ impact r, d z ∈ Icc a b) :
    change r c d ∈ Icc (a*newly r - b*missed r) (b*newly r - a*missed r) := by
  have hl := weighted_bounds (gains_meas r) (gains_sub r) hd
    (fun z hz => h z (gains_sub r hz))
  have hu := weighted_bounds (losses_meas r) (losses_sub hr) hd
    (fun z hz => h z (losses_sub hr hz))
  rw [change_rule hr hc hd]
  exact ⟨sub_le_sub hl.1 hu.2,sub_le_sub hl.2 hu.1⟩

theorem constant_difference (hr : 0 < r) (hc : IntegrableOn c (impact r)) (a : ℝ) :
    change r c (fun _ => a) = a*(newly r - missed r) := by
  rw [change_rule hr hc (const_integral r a),weighted_const,weighted_const,mul_sub]
  rfl

theorem weighted_eq (hm : MeasurableSet s) {a : ℝ} (h : ∀ z ∈ s, d z = a) :
    weighted r s d = a * fraction r s := by
  rw [← weighted_const]
  unfold weighted
  rw [setIntegral_congr_fun hm (show EqOn d (fun _ => a) s from fun z hz => h z hz)]

end QuantumLearning.Receiver.Grain.Population

#print axioms QuantumLearning.Receiver.Grain.Population.const_integral
#print axioms QuantumLearning.Receiver.Grain.Population.weighted_bounds
#print axioms QuantumLearning.Receiver.Grain.Population.uniform_bounds
#print axioms QuantumLearning.Receiver.Grain.Population.constant_difference
#print axioms QuantumLearning.Receiver.Grain.Population.weighted_eq

