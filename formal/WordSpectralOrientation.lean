import WordSpectralHalfPlane

/-!
# Centering the spectrum and attaining both extreme phases
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open Real
variable {n : Type} [Fintype n] {e : n → ℂ} {b : ℝ}

def phase (x : ℝ) := Complex.exp ((x:ℂ) * Complex.I)

lemma phase_abs (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, phase, phase, Complex.ofReal_add,add_mul, Complex.exp_add]

lemma phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase,phase,← Complex.exp_conj,Complex.ofReal_neg,map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg,neg_mul]

lemma phase_re (x : ℝ) : (phase x).re = cos x := Complex.exp_ofReal_mul_I_re _

lemma phase_zero : phase 0 = 1 := by simp [phase]

structure Arc (e : n → ℂ) (b : ℝ) where
  turn : ℂ
  angle : n → ℝ
  unit : ‖turn‖ = 1
  point : ∀ j, turn * e j = phase (angle j)
  bound : ∀ j, |angle j| ≤ b
  low : ∃ j, angle j = -b
  high : ∃ j, angle j = b

variable [Nonempty n]

theorem short_arc (he : ∀ j, ‖e j‖ = 1) (h : (0:ℂ) ∉ convexHull ℝ (Set.range e)) :
    ∃ b ∈ Ico 0 (π/2), Nonempty (Arc e b) := by
  obtain ⟨p,hp,hpos⟩ := orient h
  let a j := Complex.arg (p*e j)
  have hb (j : n) : |a j| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hpos j))
  have ht (j : n) : phase (a j) = p*e j := by
    simpa only [a,phase,norm_mul,hp,he,one_mul,Complex.ofReal_one] using
      Complex.norm_mul_exp_arg_mul_I (p * e j)
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  obtain ⟨r,_,hr⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  let c := (a l + a r)/2
  have hr' (i : n) := hr i (Finset.mem_univ i)
  have hl' (i : n) := hl i (Finset.mem_univ i)
  refine ⟨(a r-a l)/2,⟨by linarith [hr' l],by linarith [abs_lt.mp (hb l),abs_lt.mp (hb r)]⟩,
    ⟨⟨phase (-c)*p,fun j => -c+a j,by rw [norm_mul, phase_abs,hp,one_mul],
      fun j => ?_,fun j => ?_,⟨l,?_⟩,⟨r,?_⟩⟩⟩⟩
  · rw [phase_add,ht,mul_assoc]
  · unfold c
    exact abs_le.mpr ⟨by linarith [hl' j],by linarith [hr' j]⟩
  · unfold c; ring
  · unfold c; ring

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.phase_abs
#print axioms QuantumLearning.WordSpectral.phase_add
#print axioms QuantumLearning.WordSpectral.phase_neg
#print axioms QuantumLearning.WordSpectral.phase_re
#print axioms QuantumLearning.WordSpectral.phase_zero
#print axioms QuantumLearning.WordSpectral.short_arc

