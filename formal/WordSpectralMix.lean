import WordSpectralOrientation

/-!
# Combining extreme phases until a perfect decision is possible
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open Real

def boundedPair (S : Set ℂ) (b : ℝ) : Prop :=
  if b < π/2 then phase b ∈ S ∧ phase (-b) ∈ S else (0 : ℂ) ∈ S

variable {S T R : Set ℂ} {x y : ℝ}

lemma average (hs : Convex ℝ S) (h : phase x ∈ S) (h' : phase (-x) ∈ S) :
    ((Real.cos x : ℝ) : ℂ) ∈ S := by
  have ha := hs h h' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  rw [phase_neg] at ha
  have ht : (1/2:ℝ) • phase x + (1/2:ℝ) • conj (phase x) = ((Real.cos x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,smul_eq_mul,phase_re] <;> ring
  rwa [ht] at ha

lemma bracket (hs : Convex ℝ S) (h : (x:ℂ) ∈ S) (h' : (y:ℂ) ∈ S)
    (hx : x ≤ 0) (hy : 0 ≤ y) : (0:ℂ) ∈ S := by
  rcases hx.eq_or_lt with rfl|hx
  · simpa using h
  have hp : 0 < y - x := by linarith
  have he : y/(y-x) + (-x)/(y-x) = 1 := by field_simp; ring
  have ha := hs h h' (show 0 ≤ y/(y-x) by positivity)
    (show 0 ≤ (-x)/(y-x) from div_nonneg (by linarith) hp.le) he
  convert ha using 1
  rw [Complex.real_smul,Complex.real_smul]
  push_cast
  ring

theorem combine (hs : Convex ℝ R)
    (hs' : S.Nonempty) (ht' : T.Nonempty) (he : ∀ a ∈ S, ∀ b ∈ T, a*b ∈ R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : boundedPair S x) (hb : boundedPair T y) :
    boundedPair R (x+y) := by
  unfold boundedPair at *
  split at ha <;> rename_i h₁
  · split at hb <;> rename_i h₂
    · have h₃ : phase (x+y) ∈ R := by rw [phase_add]; exact he _ ha.1 _ hb.1
      have h₄ : phase (-(x+y)) ∈ R := by rw [neg_add,phase_add]; exact he _ ha.2 _ hb.2
      split
      · exact ⟨h₃,h₄⟩
      · rename_i h
        have h₅ : phase (x + -y) ∈ R := by rw [phase_add]; exact he _ ha.1 _ hb.2
        have h₆ : phase (-(x + -y)) ∈ R := by rw [neg_add,neg_neg,phase_add]; exact he _ ha.2 _ hb.1
        exact bracket hs (average hs h₃ h₄) (average hs h₅ h₆)
          (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos]))
          (cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)
    · rw [ite_eq_right (by linarith : ¬ x + y < π/2)]
      obtain ⟨a,h⟩ := hs'
      simpa using he a h _ hb
  rw [ite_eq_right (by linarith : ¬ x + y < π/2)]
  obtain ⟨b,h⟩ := ht'
  simpa using he _ ha b h

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.average
#print axioms QuantumLearning.WordSpectral.bracket
#print axioms QuantumLearning.WordSpectral.combine

