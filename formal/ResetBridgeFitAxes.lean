import ResetBridgeFitMix
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {A B W : Mat n} {u v : ℂ}

def axes (V : Submodule ℝ (Mat n)) (m : ℕ) (Y : Mat n) :=
  low V m Y ∪ (fun Z => Complex.I • Z) '' low V m Y

theorem axes_compact (V : Submodule ℝ (Mat n)) (m : ℕ) (Y : Mat n) :
    IsCompact (axes V m Y) :=
  (low_compact V m Y).union ((low_compact V m Y).image (by fun_prop))

omit [Nonempty n] [DecidableEq n] in
lemma axis_I (D Z : Mat n) : rp D (Complex.I • Z) = -(z Z D).im := by
  rw [rp,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.I_mul_re]
  rfl

omit [Nonempty n] [DecidableEq n] in
lemma both_axes (D Z : Mat n) :
    ‖z Z D‖ ^ 2 = (rp D Z) ^ 2 + (rp D (Complex.I • Z)) ^ 2 := by
  rw [axis_I, neg_sq, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rfl

omit [Nonempty n] in
lemma axis_setting (ha : A ∈ axes V m Y) :
    ∃ Z ∈ low V m Y, ∀ D, (rp D A) ^ 2 ≤ ‖z Z D‖ ^ 2 := by
  rcases ha with h|⟨Z,h,rfl⟩
  · exact ⟨_,h,fun D => by rw [both_axes]; exact le_add_of_nonneg_right (sq_nonneg _)⟩
  · exact ⟨_,h,fun D => by rw [both_axes]; exact le_add_of_nonneg_left (sq_nonneg _)⟩

def projected (V : Submodule ℝ (Mat n)) (Z : Mat n) :=
  (pairMap Z).domRestrict (space V)

omit [Nonempty n] [DecidableEq n] in
lemma projected_apply (Z : Mat n) (D : space V) :
    projected V Z D = rp D Z := rp_comm Z D

theorem complex_design (hv : traceless V) (hp : 0 < dim V) (hm : 0 < m) (hy : proc V Y) :
    ∃ v : Slots V → Mat n, (∀ i, v i ∈ low V m Y) ∧
      ∀ Z ∈ low V m Y, ∀ D ∈ space V,
        ‖z Z D‖ ^ 2 ≤ 2 * ∑ i, ‖z (v i) D‖ ^ 2 := by
  have hc (D : space V) : ContinuousOn (fun Z => projected V Z D) (axes V m Y) := by
    apply Continuous.continuousOn
    exact (z_continuous (D:Mat n)).re
  have hs (D : space V) (hd : ∀ Z ∈ axes V m Y, projected V Z D = 0) : D = 0 := by
    apply Subtype.ext
    apply low_separating hv hm hy D.prop
    intro Z hZ
    rw [← projected_apply]
    exact hd Z (Or.inl hZ)
  obtain ⟨u,hu,h⟩ := Design.rows hp (axes_compact V m Y) (projected V) hc hs
  choose v hv hval using fun i => axis_setting (hu i)
  refine ⟨v,hv,fun Z hZ D hD => ?_⟩
  have hx (A) (ha : A ∈ axes V m Y) :
      (rp D A)^2 ≤ ∑ i, ‖z (v i) D‖ ^ 2 := by
    have hz := h A ha ⟨D,hD⟩
    simp only [projected_apply] at hz
    exact hz.trans (Finset.sum_le_sum fun i _ => hval i D)
  rw [both_axes,two_mul]
  exact add_le_add (hx Z (Or.inl hZ)) (hx _ (Or.inr ⟨Z,hZ,rfl⟩))

end Fit
end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.Fit.complex_design
