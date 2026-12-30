import DustDistance

/-!
# A first geometric contact with no contact in the comparison history
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

def FirstContact (x : ℝ → ℂ) (r T : ℝ) :=
  ∃ t ∈ Ioo 0 T, ‖x t‖ = r ∧ ∀ s ∈ Ico 0 t, r < ‖x s‖

theorem first_touch {x : ℝ → ℂ} {r T : ℝ} (hT : 0 < T) (h : ContinuousOn x (Icc 0 T))
    (h0 : r < ‖x 0‖) (h1 : ‖x T‖ < r) : FirstContact x r T := by
  let S := {t : Icc (0:ℝ) T | ‖x t‖ = r}
  have hs : IsCompact S := (isClosed_eq h.norm.domRestrict continuous_const).isCompact
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hT.le h.norm
    (show r ∈ Icc ‖x T‖ ‖x 0‖ from ⟨h1.le,h0.le⟩)
  obtain ⟨τ,hτ,hmin⟩ := hs.exists_isLeast ⟨⟨t,ht⟩,he⟩
  change ‖x τ‖ = r at hτ
  have hp : 0 < τ.val := τ.property.1.lt_of_ne (fun hz => h0.ne' (hz ▸ hτ))
  have hu : τ.val < T := τ.property.2.lt_of_ne (fun hz => h1.ne (hz ▸ hτ))
  refine ⟨τ.val,⟨hp,hu⟩,hτ,fun s hst => ?_⟩
  by_contra! hn
  have hc := h.norm.mono (Icc_subset_Icc_right (hst.2.le.trans hu.le))
  obtain ⟨u,hm,he'⟩ := intermediate_value_Icc' hst.1 hc
    (show r ∈ Icc ‖x s‖ ‖x 0‖ from ⟨hn,h0.le⟩)
  have hi : u ∈ Icc 0 T := ⟨hm.1,hm.2.trans (hst.2.le.trans hu.le)⟩
  exact (hm.2.trans_lt hst.2).not_ge (hmin (show (⟨u,hi⟩ : Icc (0:ℝ) T) ∈ S from he'))

theorem no_contact {y u : ℝ → ℂ} {b : ℝ} (hb : diameter < b)
    (g : Trajectory vacuum absent finish y u) (hy : y 0 = (b:ℂ)) (hu : u 0 = 0) :
    ∀ t ∈ Icc 0 finish, diameter < ‖y t‖ := by
  intro t ht
  have hr := motion_eq g (by unfold absent; exact continuous_const) hy hu ht
  simp only [evolve,shear,forcing,pull,absent,zero_mul,smul_zero,
    intervalIntegral.integral_zero,add_zero] at hr
  rw [hr,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (diameter_pos.trans hb)]
  exact hb

theorem encounter {b : ℝ} (hb : diameter < b) (hc : b ≤ diameter + 2/10^40) :
    (∃ x v, Trajectory vacuum earth finish x v ∧ x 0 = (b:ℂ) ∧ v 0 = 0 ∧
      FirstContact x diameter finish) ∧
    (∃ y u, Trajectory vacuum absent finish y u ∧ y 0 = (b:ℂ) ∧ u 0 = 0 ∧
      ∀ t ∈ Icc 0 finish, diameter < ‖y t‖) := by
  have hp := diameter_pos.trans hb
  obtain ⟨x,v,h,hx,hv⟩ := earth_small.from_rest b
  refine ⟨⟨x,v,h,hx,hv,first_touch duration_pos (path_continuous h) ?_ ?_⟩,
    ⟨_,_,unforced _ _,rfl,rfl,no_contact hb (unforced _ _) rfl rfl⟩⟩
  · rwa [hx,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  · have he := real_axis_shortens hp h hx hv
    have hh := mul_lt_mul_of_pos_left hb change_pos
    linarith only [he,hh,hc,change_metres]

end QuantumLearning.Receiver.Grain

#print axioms QuantumLearning.Receiver.Grain.first_touch
#print axioms QuantumLearning.Receiver.Grain.no_contact
#print axioms QuantumLearning.Receiver.Grain.encounter

