import BandFlow

/-!
# The energy inequality for two different incoming paths

In a multistage device, the actual and reference inputs can differ
already at the start of a turn. The difference of endpoint potentials
is bounded by that turn's charge. No normalization of either input is
used, which permits columnwise application to an entangled input.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Filter Set MeasureTheory Band
open scoped InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
local instance realSpace : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

/-- Norm-free initial condition for the linear evolution. -/
structure PathData (D : Dynamics V) (x : V) (f : ℂ → ℝ → V) : Prop where
  start : ∀ z : ℂ, 0 ≤ z.re → f z 0 = x
  ac : ∀ z : ℂ, 0 ≤ z.re → AbsolutelyContinuousOnInterval (f z) 0 D.T
  ode : ∀ z : ℂ, 0 ≤ z.re → ∀ᵐ t ∂volume.restrict (Icc 0 D.T),
    HasDerivAt (f z) (D.gen z t (f z t)) t

/-- The omitted-drive conditions with an arbitrary input norm. -/
structure ReferenceData (D : Dynamics V) (x : V) (e w : ℝ → V) : Prop where
  start : e 0 = x
  norm : ∀ t ∈ Icc 0 D.T, ‖e t‖ = ‖x‖
  ac : AbsolutelyContinuousOnInterval e 0 D.T
  cost : IntervalIntegrable (fun t => ‖w t‖^2) volume 0 D.T
  data : ∀ᵐ t ∂volume.restrict (Icc 0 D.T), D.G t (e t) = 0 ∧ D.A t (e t) = 0 ∧
    ∃ v : V, HasDerivAt e v t ∧ ∀ h : V, ⟪h,D.K t (e t) - v⟫_ℂ = ⟪D.A t h,w t⟫_ℂ

variable {D : Dynamics V} {x r : V} {f : ℂ → ℝ → V} {e w : ℝ → V}

theorem PathData.normalized (h : PathData D x f) (hx : ‖x‖ = 1) : D.Solution f x :=
  ⟨hx, h.start, h.ac, h.ode⟩

theorem ReferenceData.normalized (h : ReferenceData D r e w) (hr : ‖r‖ = 1) :
    D.Reference e w r :=
  ⟨h.start, fun t ht => (h.norm t ht).trans hr, h.ac, h.cost, h.data⟩

def potential (y : ℝ) (x r : V) : ℝ := y * ‖x-r‖^2 - (y/2) * ‖x‖^2

omit [InnerProductSpace ℂ V] in
theorem potential_isometry {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℂ V] (T : V →ₗᵢ[ℂ] W) (y : ℝ) (x r : V) :
    potential y (T x) (T r) = potential y x r := by
  rw [potential, potential, ← map_sub, T.norm_map, T.norm_map]

theorem potential_step (S : PathData D x f) (F : ReferenceData D r e w)
    {y : ℝ} (hy : 0 < y) :
    potential y (f y D.T) (e D.T) ≤ potential y x r + D.cost w := by
  let p := fun t => potential y (f y t) (e t)
  have hz : 0 ≤ (y : ℂ).re := hy.le
  have hac : AbsolutelyContinuousOnInterval p 0 D.T :=
    ((ac_norm_sq ((S.ac y hz).sub F.ac)).const_mul y).sub
      ((ac_norm_sq (S.ac y hz)).const_mul (y/2))
  have hle : ∀ᵐ t ∂volume.restrict (Icc 0 D.T), deriv p t ≤ ‖w t‖^2 := by
    filter_upwards [S.ode y hz, F.data, D.dissipative] with t ht he hd
    obtain ⟨hg,ha,v,hv,hv'⟩ := he
    have heq : D.gen y t (f y t) - v =
        D.gen y t ((f y - e) t) + (D.K t (e t) - v) := by
      rw [Pi.sub_apply, map_sub, Dynamics.gen_apply _ _ _ (e t), hg, smul_zero]
      abel
    have hw : D.A t ((f y - e) t) = D.A t (f y t) := by
      rw [Pi.sub_apply, map_sub, ha, sub_zero]
    have hder := (((ht.sub hv).norm_sq.const_mul y).sub (ht.norm_sq.const_mul (y/2))).deriv
    change deriv p t = _ at hder
    rw [hder, heq, inner_add_right, hd, hd, Complex.ofReal_re,
      real_inner_eq_re_inner ℂ _ (D.K t (e t) - v), hv', hw, ← real_inner_eq_re_inner ℂ]
    linarith only [Dynamics.square_complete (D.A t (f y t)) (w t) y]
  have h := ac_bound hac D.T0 F.cost hle
  have h0 : p 0 = potential y x r := by unfold p; rw [S.start y hz, F.start]
  rw [h0] at h
  exact (sub_le_iff_le_add'.mp h)

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.potential_step

