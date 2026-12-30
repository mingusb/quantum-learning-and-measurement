import WordSpectralVelocity

/-!
# Band-limited families and finite sums with different dimensions
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Real
variable [Fintype ι] {x : ι → ℝ} {v : ι → E} {b : ℝ}

variable {f : ℝ → E}

def Band (b : ℝ) (f : ℝ → E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → ℝ) (v : I → E),
    (∀ i, |x i| ≤ b) ∧ f = packet x v

omit [Fintype ι] in
theorem Band.endpoint_bound (h : Band b f) (hb : b ≤ π/2) (hn : ∀ t, ‖f t‖^2 = 1) :
    cos b ≤ (⟪f (-1/2),f (1/2)⟫_ℂ).re := by
  obtain ⟨I,a,x,v,hx,rfl⟩ := h
  exact endpoint hn hb hx

omit [Fintype ι] in
theorem Band.deriv_bound (h : Band b f) (hn : ∀ t, ‖f t‖^2 = 1) :
    ‖deriv f 0‖^2 ≤ b^2 := by
  obtain ⟨I,a,x,v,hx,rfl⟩ := h
  exact bounded_energy hn hx

omit [Fintype ι] in
theorem Band.mono {d : ℝ} (h : Band b f) (hd : b ≤ d) : Band d f := by
  obtain ⟨I,a,x,v,hx,hf⟩ := h
  exact ⟨I,a,x,v,fun i => (hx i).trans hd,hf⟩

theorem sum_band {g : ι → ℝ → E} (h : ∀ i, Band b (g i)) :
    Band b (fun t => ∑ i, g i t) := by
  choose I inst x v hx hv using h
  let _ : ∀ i, Fintype (I i) := inst
  refine ⟨Σ i, I i, inferInstance, fun p => x p.1 p.2, fun p => v p.1 p.2,
    fun p => hx p.1 p.2, ?_⟩
  funext t
  rw [packet,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => congrFun (hv i) t

omit [Fintype ι] in
theorem constant_band (z : E) : Band 0 (fun _ => z) := by
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => z,by simp,?_⟩
  ext t
  simp [packet,wave_origin]

omit [Fintype ι] in
theorem Band.vector {g : ℝ → ℂ} (h : Band b g) (v : E) :
    Band b (fun t => g t • v) := by
  obtain ⟨I,a,x,c,hx,rfl⟩ := h
  refine ⟨I,a,x,fun i => c i • v,hx,?_⟩
  funext t
  simp only [packet,Finset.sum_smul,smul_smul,smul_eq_mul]

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.Band.endpoint_bound
#print axioms QuantumLearning.WordSpectral.Band.deriv_bound
#print axioms QuantumLearning.WordSpectral.Band.mono
#print axioms QuantumLearning.WordSpectral.sum_band
#print axioms QuantumLearning.WordSpectral.constant_band
#print axioms QuantumLearning.WordSpectral.Band.vector

