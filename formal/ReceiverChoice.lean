import ReceiverDigits

/-!
# Continuous optimal strengths at every regular fit in the enclosure
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase Filter Topology

def choiceAt (w : Fit) := Classical.choose (full_best w)
def efficiency (b : Step → ℝ) (i : Step) := b i / normalizer (lossRatios exposureLoss) b

theorem choice_spec (w : Fit) : Maximizes w (choiceAt w) :=
  Classical.choose_spec (full_best w)

variable {w : Fit}

theorem choice_continuous (h : Window protectedFit.center protectedRadius w) :
    ContinuousAt choiceAt w := by
  change Tendsto choiceAt (𝓝 w) (𝓝 (choiceAt w))
  by_contra hn
  obtain ⟨s,hs,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨v,hv,he⟩ := exists_seq_forall_of_frequently hf
  have hc : ∀ n, (choiceAt ∘ v) n ∈ cube Step := fun n => (choice_spec (v n)).1
  obtain ⟨b,hb,φ,hφ,ht⟩ := (cube_compact Step).tendsto_subseq hc
  have hm := Maximizes.closed (v := v ∘ φ) (c := (choiceAt ∘ v) ∘ φ)
    (fun n => choice_spec (v (φ n))) (hv.comp hφ.tendsto_atTop) ht hb
  rw [hm.unique (choice_spec w) h] at ht
  obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, ((choiceAt ∘ v) ∘ φ) n ∈ s from ht hs).exists
  exact he (φ n) hn

theorem efficiency_continuous (i : Step) : Continuous (fun b => efficiency b i) := by
  have hn : Continuous (normalizer (lossRatios exposureLoss)) := by
    refine continuous_finsetProd _ fun j _ => ?_
    exact (continuous_const.add (continuous_const.mul ((continuous_apply j).pow 2))).sqrt
  exact (continuous_apply i).div hn (fun b => (normalizer_pos ratios_pos b).ne')

def atSettings (b : Step → ℝ) (v : Fit) :=
  response (demand v) (lossRatios exposureLoss) b

theorem sum_efficiency (b : Step → ℝ) (v : Fit) :
    atSettings b v = ∑ i, demand v i * efficiency b i := by
  simp only [atSettings,response,signal,efficiency,Finset.sum_div,mul_div_assoc]

theorem demand_change (w v : Fit) (i : Step) :
    |demand v i - demand w i| ≤ 12*‖v-w‖ := by
  have hw : Window w ‖v-w‖ v :=
    ⟨by simpa only [Prod.fst_sub,Real.norm_eq_abs] using norm_fst_le (v-w),
     by simpa only [Prod.snd_sub,Real.norm_eq_abs] using norm_snd_le (v-w)⟩
  have hv : Window v ‖v-w‖ w := by
    unfold Window
    rw [abs_sub_comm w.1,abs_sub_comm w.2]
    exact hw
  have hh := panel_change (exposures i) hw
  have hh' := panel_change (exposures i) hv
  unfold demand
  exact abs_le.mpr ⟨by linarith only [hh'],by linarith only [hh]⟩

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.choice_spec
#print axioms QuantumLearning.Receiver.choice_continuous
#print axioms QuantumLearning.Receiver.efficiency_continuous
#print axioms QuantumLearning.Receiver.sum_efficiency
#print axioms QuantumLearning.Receiver.demand_change

