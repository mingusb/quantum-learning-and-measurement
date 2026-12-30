import WordSpectralPair
import WordSpectralResponse

/-!
# A short relative interpolation has the stipulated bandwidth
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}

variable {b : ℝ} {a : n → ℝ}

def along (U Q : Mat n) (a : n → ℝ) (t : ℝ) : Mat n :=
  U * Q * diagonal (fun j => phase (a j * (t+1/2))) * Qᴴ

lemma phases (f : n → ℝ) :
    (diagonal fun j => phase (f j))ᴴ * diagonal (fun j => phase (f j)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Complex.conj_mul',phase_abs]
  simp [hij]

lemma along_valid (hu : Uᴴ * U = 1) (hq : Qᴴ * Q = 1) (t : ℝ) :
    (along U Q a t)ᴴ * along U Q a t = 1 := by
  unfold along
  apply multiply (multiply (multiply hu hq) (phases _))
  rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hq]

lemma phase_wave (x t : ℝ) : phase (x * (t+1/2)) = phase (x/2) * wave x t := by
  rw [phase,wave,phase,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma phase_band {x : ℝ} (h : |b| ≤ x) : Band x (fun t => phase (b * (t+1/2))) := by
  simp_rw [phase_wave]
  exact ((wave_band b).mono h).const_mul _

theorem along_band (h : ∀ j, |a j| ≤ b) (i j : n) :
    Band b (fun t => along U Q a t i j) := by
  unfold along
  apply sum_band
  intro k
  simp only [Matrix.mul_diagonal,mul_right_comm ((U * Q) i k) _ (Qᴴ k j)]
  exact (phase_band (h k)).const_mul _

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.phases
#print axioms QuantumLearning.WordSpectral.along_valid
#print axioms QuantumLearning.WordSpectral.phase_wave
#print axioms QuantumLearning.WordSpectral.phase_band
#print axioms QuantumLearning.WordSpectral.along_band

