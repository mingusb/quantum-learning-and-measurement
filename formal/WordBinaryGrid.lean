import WordBinaryMatrix

/-!
# A binary tester from the best of 32 directions

The final phase aligns the difference of the two products. The
acceptance formula is valid for every independent assignment, not only
for the two promises. Both positive effects are fixed in advance.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordBinary

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Stream.Spaces n} {X Y Z F : ∀ i, Mat (n i)} {T : ℝ}

structure Certificate (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) (T : ℝ)
    (Z : ∀ i, Mat (n i)) (u : ℂ) (H K : Mat (∀ i, n i)) : Prop where
  feasible : ∀ i, cross (V i) (Z i)
  unit : u * conj u = 1
  valid : Stream.joint V H K
  probability : ∀ S, (∀ i, proc (V i) (S i)) →
    rp H (Stream.tensor S) = Stream.phaseBit u S Z
  contrast : T / 6 ≤ Stream.phaseBit u Y Z - Stream.phaseBit u X Z

def achievable (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) (T : ℝ) : Prop :=
  ∃ Z u H K, Certificate V X Y T Z u H K

theorem Certificate.advantage {u : ℂ} {H K : Mat (∀ i, n i)}
    (h : Certificate V X Y T Z u H K)
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    T / 6 ≤ |rp H (Stream.tensor Y) - rp H (Stream.tensor X)| := by
  rw [h.probability Y hy, h.probability X hx]
  exact h.contrast.trans (le_abs_self _)

theorem readout (hz : ∀ i, cross (V i) (Z i))
    (hg : T / 6 ≤ ‖(∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace‖ / 2) :
    ∃ u H K, Certificate V X Y T Z u H K := by
  obtain ⟨u, hu, he⟩ := Phase.align ((∏ i, (Y i * Z i).trace) - ∏ i, (X i * Z i).trace)
  have hz' := hz
  choose F G hf hg' hb using hz'
  refine ⟨u, _, _, hz, hu, Stream.quadrature_joint hf hg' hb hu, ?_, ?_⟩
  · intro S hs
    rw [quadrature_rp (Stream.tester_rp_tensor hf hs) (Stream.tester_rp_tensor hg' hs)
      (Stream.tensor_psd fun i => (hs i).1).isHermitian, Stream.tensor_pair]
    rfl
  · rw [Stream.phaseBit, Stream.phaseBit, ← sub_div, add_sub_add_left_eq_sub,
      ← Complex.sub_re, ← mul_sub, he, Complex.ofReal_re]
    exact hg

theorem from_score {κ : ℝ} {W : ∀ i, Mat (n i)}
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hw : ∀ i, cross (V i) (W i)) (hf : ∀ i, tester (V i) (F i))
    (hs : 63 / 64 * κ ≤ Stream.binaryScore X Y W) (ht : T ≤ min 1 (21 / 32 * κ)) :
    ∃ u H K, Certificate V X Y T (design X Y W F) u H K := by
  obtain ⟨hz, hg⟩ := design_sixth hx hy hw hf hs ht
  exact readout hz hg

variable [∀ i, Nonempty (n i)]

/-- The best recovered block from any family of 32 exact optimizers. -/
theorem grid_sixth {r : Fin 32 → ℝ} {W : Fin 32 → ∀ i, Mat (n i)}
    (hgrid : Stream.binaryGrid V X Y r W) (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hf : ∀ i, tester (V i) (F i))
    (ht : T ≤ min 1 (21 / 32 * Stream.kappa V X Y)) :
    ∃ j : Fin 32, (∀ i, cross (V i) (((r j)⁻¹ • W j) i)) ∧
      (∀ l, Stream.binaryScore X Y ((r l)⁻¹ • W l) ≤ Stream.binaryScore X Y ((r j)⁻¹ • W j)) ∧
      ∃ u H K, Certificate V X Y T (design X Y ((r j)⁻¹ • W j) F) u H K := by
  obtain ⟨j, hw, hb, hs⟩ := hgrid.best hv hx hy
  have hs' := (mul_le_mul_of_nonneg_right Phase.cos_grid.le
    (Stream.kappa_nonneg hv hx hy)).trans hs
  exact ⟨j, hw, hb, from_score hx hy hw hf hs' ht⟩

theorem from_upper (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (ht : T ≤ min 1 (21 / 32 * Stream.kappa V X Y)) :
    achievable V X Y T := by
  obtain ⟨r, W, hg⟩ := Stream.binaryGrid.exists_solutions hv hx hy
  obtain ⟨j, _, _, u, H, K, hc⟩ := grid_sixth hg hv hx hy (fun i => uniform_tester (hv i)) ht
  exact ⟨_, u, H, K, hc⟩

/-- Unconditional comparison to every joint test of one heterogeneous list. -/
theorem list_sixth (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    achievable V X Y (Stream.tAll V X Y) :=
  from_upper hv hx hy (Stream.tAll_upper hv hx hy)

theorem joint_sixth (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∃ H K, Stream.joint V H K ∧
      Stream.tAll V X Y / 6 ≤ |rp H (Stream.tensor Y) - rp H (Stream.tensor X)| := by
  obtain ⟨_, _, H, K, h⟩ := list_sixth hv hx hy
  exact ⟨H, K, h.valid, h.advantage hx hy⟩

#print axioms Certificate.advantage
#print axioms readout
#print axioms from_score
#print axioms grid_sixth
#print axioms from_upper
#print axioms list_sixth
#print axioms joint_sixth

end QuantumLearning.WordBinary
