import KerrPolarStart

/-!
# A common chart for the radial and angular equations
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

def minoClock (a R e l q : ℝ) := primitive (minoRate a R e l q)

def span (a R e l q : ℝ) := minoClock a R e l q (length a R) + 1

theorem padded {S : Set ℝ} {b : ℝ} (h : Icc 0 b ⊆ S)
    (h₀ : S ∈ 𝓝 0) (hb : S ∈ 𝓝 b) (p : 0 < b) :
    ∃ s : Set ℝ, Domain s ∧ b ∈ s ∧ s ⊆ S := by
  obtain ⟨u,v,hu,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp h₀
  obtain ⟨w,d,hw,hd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hb
  refine ⟨Ioo u d,⟨isOpen_Ioo,convex_Ioo _ _,hu.1,p.trans hw.2⟩,⟨hu.1.trans p,hw.2⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  rcases lt_or_ge y 0 with n|n
  · exact hv ⟨hy,n.trans hu.2⟩
  rcases le_or_gt y b with g|g
  · exact h ⟨n,g⟩
  · exact hd ⟨hw.1.trans g,hy'⟩

theorem common_chart (p : Permit a R e l q) :
    let T := span a R e l q
    0 < T ∧ ∃ s, Interval a R e l q s ∧ MapsTo (minoClock a R e l q) s (Ioo (-T) T) := by
  obtain ⟨s,d⟩ := covers p
  let m := minoClock a R e l q
  let T := span a R e l q
  have k := length_pos p
  have g : StrictMonoOn m s := primitive_strict (mino_ok d)
  have e : m 0 = 0 := prim_zero _
  have b := g d.zero d.last k
  rw [e] at b
  have t : 0 < T := add_pos b zero_lt_one
  let S := s ∩ m ⁻¹' (Ioo (-T) T)
  have h : Icc 0 (length a R) ⊆ S := by
    intro x hx
    have hs := d.cv.ordConnected.out d.zero d.last hx
    have g₁ := g.monotoneOn d.zero hs hx.1
    have g₂ := g.monotoneOn hs d.last hx.2
    rw [e] at g₁
    exact ⟨hs,lt_of_lt_of_le (neg_lt_zero.mpr t) g₁, g₂.trans_lt (lt_add_one _)⟩
  have f (y : ℝ) (hy : y ∈ Icc 0 (length a R)) : S ∈ 𝓝 y := by
    have u := h hy
    have c : ContinuousAt m y :=
      (primitive_rate d.toDomain (mino_ok d).cont u.1).continuousAt
    exact inter_mem (d.op.mem_nhds u.1) (c.preimage_mem_nhds (isOpen_Ioo.mem_nhds u.2))
  obtain ⟨r,hr,hl,sub⟩ := padded h (f _ (left_mem_Icc.mpr k.le)) (f _ (right_mem_Icc.mpr k.le)) k
  exact ⟨t,r,⟨hr,hl,fun _ hx => d.positive _ (sub hx).1,fun _ hx => d.potential _ (sub hx).1⟩,
    fun _ hx => (sub hx).2⟩

end QuantumLearning.Tidal.Flow.Infall

#print axioms QuantumLearning.Tidal.Flow.Infall.padded
#print axioms QuantumLearning.Tidal.Flow.Infall.common_chart

