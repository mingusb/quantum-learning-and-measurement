import StopBridgeGradientArchive
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
def expected (P : Ω → E → ℝ) (Z : Ω → ℝ) (x : E) := ∑ y, Z y * P y x

def derivatives (P : Ω → E → ℝ) (Z : Ω → ℝ) (g : E →L[ℝ] ℝ) :=
  HasFDerivAt (expected P Z) g 0

theorem derivatives.lines (h : derivatives P Z g) : Calibrated P Z g := by
  intro v
  have he : HasFDerivAt (expected P Z) g ((0:ℝ) • v) := by simpa only [derivatives,zero_smul] using h
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  exact he.comp_hasDerivAt 0 hv

theorem full (h : ∀ y, DifferentiableAt ℝ (P y) 0) (hy : Calibrated P Z g) :
    derivatives P Z g := by
  have hd : DifferentiableAt ℝ (expected P Z) 0 :=
    DifferentiableAt.fun_sum (A:=fun y x => Z y * P y x) (u:=univ)
      fun y _ => (h y).const_mul _
  have hh : derivatives P Z (fderiv ℝ (expected P Z) 0) := hd.hasFDerivAt
  have he : fderiv ℝ (expected P Z) 0 = g :=
    ContinuousLinearMap.ext fun v => (hh.lines v).unique (hy v)
  exact he ▸ hh

def variances (A : Procedures E) (g : E →L[ℝ] ℝ) :=
  {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Z : Ω → ℝ),
    A Ω P ∧ derivatives P Z g ∧ risk P Z = r}

theorem subset (A : Procedures E) (g : E →L[ℝ] ℝ) :
    variances A g ⊆ risks A g := by
  rintro r ⟨Ω,f,P,Z,hp,hz,he⟩
  exact ⟨Ω,f,P,Z,hp,hz.lines,he⟩

#print axioms derivatives.lines
#print axioms full
#print axioms subset
end Gradient
end QuantumLearning.StopBridge
