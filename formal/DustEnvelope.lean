import DustInput

/-!
# A uniform norm bound including times between samples
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

def contained (p : Point) := decide (|p.x| + |p.y| ≤ 10^27)
def containedPanel (p : Panel) := contained p.a && contained p.b && contained p.c

theorem pair_bound {p : Point} (h : contained p = true) : ‖pair p‖ ≤ 10^27 := by
  have hp := of_decide_eq_true h
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast,Complex.norm_intCast]
  exact_mod_cast hp

theorem arc_bound {p : Panel} {t : ℝ} (h : containedPanel p = true) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖arc p t‖ ≤ 6*10^27 := by
  simp only [containedPanel,Bool.and_eq_true] at h
  have ha : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hb : |1-2*t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hc : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hd : |2*t-1| ≤ 1 := (abs_sub_comm _ _).trans_le hb
  have h1 := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_one)
    (pair_bound h.1.1) (norm_nonneg _) (by norm_num)
  have h2 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4))
    ha (abs_nonneg _) (by norm_num)) (pair_bound h.1.2) (norm_nonneg _) (by norm_num)
  have h3 := mul_le_mul (mul_le_mul hc hd (abs_nonneg _) zero_le_one)
    (pair_bound h.2) (norm_nonneg _) (by norm_num)
  unfold arc
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [h1,h2,h3]

theorem wave_bound {ps : List Panel} (hp : ps.all containedPanel = true)
    {t : ℝ} (ht : t ∈ Icc 0 (ps.length:ℝ)) : ‖wave ps t‖ ≤ 6*10^27 := by
  induction ps generalizing t with
  | nil => simp [wave]
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    rw [wave]
    split
    · exact arc_bound hp.1 ⟨ht.1,by assumption⟩
    · rename_i h
      have he := ht.2
      rw [List.length_cons,Nat.cast_add_one] at he
      have hh : ps ≠ [] := by
        intro hn
        simp only [hn,List.length_nil,Nat.cast_zero,zero_add] at he
        exact h he
      rw [ite_eq_right hh]
      exact ih hp.2 ⟨by linarith,by linarith⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 2700000

theorem all_samples : template.all containedPanel = true := by decide +kernel

def amplitude : ℝ := 1/10^42

theorem earth_bound {t : ℝ} (ht : t ∈ Icc 0 finish) : ‖earth t‖ ≤ amplitude := by
  have hv : t/tick ∈ Icc 0 (template.length:ℝ) := by
    rw [template_size]
    unfold tick
    obtain ⟨ht0,h1⟩ := ht
    unfold finish at h1
    exact ⟨by positivity,by norm_num; linarith⟩
  rw [earth,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (wave_bound all_samples hv) (by positivity))
  norm_num [amplitude]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.pair_bound
#print axioms QuantumLearning.Receiver.Grain.arc_bound
#print axioms QuantumLearning.Receiver.Grain.wave_bound
#print axioms QuantumLearning.Receiver.Grain.all_samples
#print axioms QuantumLearning.Receiver.Grain.earth_bound

