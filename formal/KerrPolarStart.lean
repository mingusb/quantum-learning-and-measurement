import KerrPolarTrajectory

/-!
# Either sign of the initial polar velocity, including a zero amplitude
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000


variable {A B C l q x w T : ℝ} {z v : ℝ → ℝ}

theorem reverse (h : PolarArc A l q T x w z v) :
    PolarArc A l q T x (-w) (fun t => z (-t)) (fun t => -v (-t)) := by
  have e (t : ℝ) (ht : t ∈ Ioo (-T) T) : -t ∈ Ioo (-T) T := by
    exact ⟨neg_lt_neg ht.2,by linarith [ht.1]⟩
  refine ⟨by simp [h.position],by simp [h.velocity],fun t ht => h.extent _ (e t ht),?_,?_⟩
  · intro t ht
    have a := (h.deriv _ (e t ht)).comp t (hasDerivAt_id' t).neg
    rw [mul_neg_one] at a
    exact a
  · intro t ht
    rw [neg_sq]
    exact h.carter _ (e t ht)

theorem latitude_exists (hx : x^2 ≤ 1) (hq : 0 ≤ q) (hz : A*x^2 ≤ q)
    (h : w^2 = polar A l q (x^2)) (ht : 0 < T) : ∃ z v, PolarArc A l q T x w z v := by
  obtain ⟨b,⟨k,g⟩,j,m⟩ := turning ⟨sq_nonneg x,hx⟩ hq hz (h ▸ sq_nonneg _)
  rcases ((sq_nonneg x).trans k).eq_or_lt with hb|hb
  · subst b
    have a : x = 0 := by nlinarith
    have r : q = 0 := by simpa [polar] using m
    have u : w = 0 := by rw [a,r] at h; simp [polar] at h; exact h
    subst x w
    exact ⟨fun _ => 0,fun _ => 0,⟨rfl,rfl,by simp,fun t _ => hasDerivAt_const t _,
      by simp [polar,r]⟩⟩
  · obtain ⟨c,hc,hd,f⟩ := factor_polar ⟨hb,g⟩ hq j m
    obtain ⟨u,hu⟩ := reach_value hb k
    obtain ⟨z,v,e⟩ := polar_path ⟨hb,g⟩ hc hd f ht u
    have hrate := polar_rate hb.le hc hd f u
    rw [hu, ← h] at hrate
    rw [hu] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrate with h₁|h₁
    · rw [h₁] at e
      exact ⟨z,v,e⟩
    · rw [h₁] at e
      exact ⟨_,_,by simpa using reverse e⟩

end QuantumLearning.Tidal.Flow.Infall

#print axioms QuantumLearning.Tidal.Flow.Infall.reverse
#print axioms QuantumLearning.Tidal.Flow.Infall.latitude_exists

