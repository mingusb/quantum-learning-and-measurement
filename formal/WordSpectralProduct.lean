import WordSpectralBand

/-!
# Adding frequency bounds across the selected calls
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {ι : Type} {b d : ℝ} {f g : ℝ → ℂ}

lemma wave_add (x y t : ℝ) : wave (x+y) t = wave x t * wave y t := by
  rw [wave,wave,wave,← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

lemma wave_band (x : ℝ) : Band |x| (wave x) := by
  refine ⟨Unit,inferInstance,fun _ => x,fun _ => 1,fun _ => le_rfl,?_⟩
  funext t
  simp [packet]

theorem Band.mul (hf : Band b f) (hg : Band d g) :
    Band (b+d) (fun t => f t * g t) := by
  obtain ⟨I,a,x,c,hx,rfl⟩ := hf
  obtain ⟨J,l,y,e,hy,rfl⟩ := hg
  refine ⟨I × J,inferInstance,fun p => x p.1 + y p.2,fun p => c p.1 * e p.2,
    fun p => (abs_add_le _ _).trans (add_le_add (hx p.1) (hy p.2)),?_⟩
  funext t
  simp only [packet,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,smul_eq_mul,wave_add]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Band.const_mul (hf : Band b f) (z : ℂ) : Band b (fun t => z*f t) := by
  simpa only [zero_add] using (constant_band z).mul hf

theorem prod_band {a : ι → ℝ} {h : ι → ℝ → ℂ} (hp : ∀ i, Band (a i) (h i))
    (s : Finset ι) : Band (∑ i ∈ s, a i) (fun t => ∏ i ∈ s, h i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_band (1:ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hp i).mul ih

theorem ket_band [Fintype ι] {v : ℝ → EuclideanSpace ℂ ι}
    (h : ∀ i, Band b (fun t => v t i)) : Band b v := by
  classical
  have hv : v = fun t => ∑ i, v t i • EuclideanSpace.single i (1:ℂ) := by
    ext t i
    simp [Pi.single_apply]
  rw [hv]
  exact sum_band (g := fun i t => v t i • EuclideanSpace.single i (1:ℂ))
    (fun i => (h i).vector _)

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.wave_add
#print axioms QuantumLearning.WordSpectral.wave_band
#print axioms QuantumLearning.WordSpectral.Band.mul
#print axioms QuantumLearning.WordSpectral.Band.const_mul
#print axioms QuantumLearning.WordSpectral.prod_band
#print axioms QuantumLearning.WordSpectral.ket_band

