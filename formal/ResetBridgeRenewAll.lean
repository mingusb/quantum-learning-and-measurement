import ResetBridgeRenewMargin
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}

theorem from_fit (hv : traceless V) (hx : proc V X) (hy : proc V Y) (hξ : 0 < ξ)
    (hb : 0 < b) (hbR : b = R ∨ 1 ≤ 128 * b * Fit.scale (dim V) N ξ)
    (hp : proxySq V X Y b ≤ 80*Fit.scale (dim V) N ξ) :
    allStops V N R ξ X Y := by
  intro m L hs
  have hn : 0 ≤ Fit.scale (dim V) N ξ := by unfold Fit.scale; positivity
  have hq := price_nonneg m b L
  have hr := price_nonneg m R L
  have hshort (h : price m b L ≤ 2*price m R L) :
      √(60 * price m b L)*proxy V X Y b ≤ margin (dim V) N ξ (12*price m R L) := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (proxy_nonneg _ _ _ _))
      (margin_nonneg _ _ _ _)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),proxy_sq,margin_sq _ _ hξ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp hq,mul_le_mul_of_nonneg_right h hn]
  rcases hbR with he|he
  · exact (segment hv hx hy hs hb).trans (min_le_min le_rfl (hshort (by rw [he];linarith)))
  rcases le_or_gt m b with hm|hm
  · exact (segment hv hx hy hs hb).trans (min_le_min le_rfl (hshort
      ((price_short hm hb L).trans (mul_le_mul_of_nonneg_left (price_ge _ _ _) (by norm_num)))))
  have hh : (b:ℝ) ≤ price m R L := (Nat.cast_le.mpr hm.le).trans (price_ge _ _ _)
  exact (dstop_range hx hy _).2.trans (le_min le_rfl (margin_large hξ (by positivity)
    (he.trans (mul_le_mul_of_nonneg_right (by linarith only [hh,hr]) hn))))

def common (V : Submodule ℝ (Mat A)) (N R : ℕ) (ξ : ℝ) (X Y : Mat A) :=
  allUses V N R ξ X Y ∧ allStops V N R ξ X Y

theorem simultaneous (hv : traceless V) (hn : 0 < N) (hr : 0 < R)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ P : Eval A (Model V), Lab V R N P ∧
      ∀ X, proc V X → P X (miss (fun W => common V N R ξ X W.val)) ≤ 2*ξ := by
  by_cases hd : dim V = 0
  · exact Fit.fixed _ (fun _ hx Y => ⟨constant_bound hd hx Y.prop N R ξ,
      stop_constant hd hx Y.prop N R ξ⟩) N R (by positivity)
  by_cases hu : Fit.scale (dim V) N ξ ≤ 1/64
  · obtain ⟨hb,_,hbR,P,hP,h⟩ := accurate_model hv (Nat.pos_of_ne_zero hd) hn hr hξ hξ' hu
    exact ⟨P,hP,fun X hx => hP.improve hx (fun W hw =>
      ⟨from_proxy hv hx W.prop hξ hb hbR hw,from_fit hv hx W.prop hξ hb hbR hw⟩) (h X hx)⟩
  exact Fit.fixed _ (fun _ hx Y => ⟨trivial_bound hv hx Y.prop hr hξ (lt_of_not_ge hu),
    stop_trivial hv hx Y.prop hξ (lt_of_not_ge hu) R⟩) N R (by positivity)

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.from_fit
#print axioms QuantumLearning.Reset.Renewal.simultaneous
