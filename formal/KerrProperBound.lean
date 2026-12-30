import KerrTransit

/-!
# Duration and transverse crossing without an assumed flight time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

def sigma (a R e l q : ℝ) (s : Set ℝ) (z : ℝ → ℝ) (t : ℝ) :=
  weight a R z (path s a R e l q z t)

theorem compatible (p : Permit a R e l q) (d : Interval a R e l q s)
    (c : ContinuousOn z s) (ht : t ∈ Icc 0 (arrival a R e l q z)) :
    sigma a R e l q s z t ^ 2 * speed s a R e l q z t ^ 2 =
      radial a e l q (position s a R e l q z t) :=
  speed_identity d z (clock p d c ht).2.1

theorem on_time (p : Permit a R e l q) (d : Interval a R e l q s) (c : ContinuousOn z s)
    (b : ∀ y ∈ Icc 0 (length a R), z y ^ 2 ≤ 1) :
    arrival a R e l q z ≤ limitTime a R := by
  have h := arrival_pos p d c
  have g := elapsed_bound (r:=position s a R e l q z) (s:=sigma a R e l q s z)
    p.spin p.start.le h p.energy p.carter p.angle
    (fun _ ht => ⟨(horizon_bounds a).1.trans (in_range p d c ht).1,(in_range p d c ht).2⟩)
    (fun _ ht => latitude_factor p.spin (b _ (clock p d c ht).1) (in_range p d c ht).1)
    (speed_continuous p d c) (inward p d c (left_mem_Icc.mpr h.le))
    (fun _ => radial_deriv p d c) (fun _ => compatible p d c)
  rw [at_start d c,arrives d c] at g
  exact g

theorem through (p : Permit a R e l q) (d : Interval a R e l q s) (c : ContinuousOn z s)
    (b : ∀ y ∈ Icc 0 (length a R), z y ^ 2 ≤ 1) :
    Passes a R (position s a R e l q z) (speed s a R e l q z) := by
  have h := arrival_pos p d c
  have hu := right_mem_Icc.mpr h.le
  exact ⟨_,⟨h,on_time p d c b⟩,arrives d c,fun _ => exterior p d c,
    fun _ => inward p d c,transverse (arrives d c) (radial_deriv p d c hu) (inward p d c hu)⟩

end QuantumLearning.Tidal.Flow.Infall

#print axioms QuantumLearning.Tidal.Flow.Infall.compatible
#print axioms QuantumLearning.Tidal.Flow.Infall.on_time
#print axioms QuantumLearning.Tidal.Flow.Infall.through

