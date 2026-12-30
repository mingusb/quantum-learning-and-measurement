import StopBridgeNoisePaths
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

variable {Q : Mat (D × D) → Y → ℝ}

def pathAmplitude (K : ∀ y, Slots (N y) D → ℂ) (V : Mat D) (y : Y) :=
  ∑ s, K y s * productKet (N y) V s

def pathLaw (K : ∀ y, Slots (N y) D → ℂ) (C : Mat (D × D)) (y : Y) :=
  let J : Matrix Unit (Slots (N y) D) ℂ := fun _ s => K y s
  rp (Jᴴ * J) (copies (N y) C)

variable (K : ∀ y, Slots (N y) D → ℂ)

omit [DecidableEq D] [Fintype Y] in
theorem path_pure (V : Mat D) :
    pathLaw K (choiOp V) = squareLaw (pathAmplitude K V) := by
  funext y
  let J : Matrix Unit (Slots (N y) D) ℂ := fun _ s => K y s
  have he := law_row (K:=fun _ : Unit => J) (H:=fun _ => Jᴴ * J) (fun _ => rfl) V ()
  rw [Fintype.sum_unique] at he
  exact he

omit [Fintype Y] in
theorem path_minor (V : Mat D) (hv : choiOp V ≤ C) (y : Y) :
    ‖pathAmplitude K V y‖^2 ≤ pathLaw K C y := by
  let J : Matrix Unit (Slots (N y) D) ℂ := fun _ s => K y s
  have hh := rp_nonneg (posSemidef_conjTranspose_mul_self J)
    (Matrix.le_iff.mp (copies_mono hv (N y)))
  rw [rp,Matrix.mul_sub,trace_sub,Complex.sub_re] at hh
  change squareLaw (pathAmplitude K V) y ≤ _
  rw [← path_pure]
  exact sub_nonneg.mp hh

theorem graph (ht : ∀ C, Channel C → ∑ y, pathLaw K C y = 1)
    (hr : ∀ y, T y ∈ Set.Icc (0:ℝ) 1) : Process (pathAmplitude K) N (pathLaw K) T := by
  refine ⟨fun y => ⟨K y, fun _ => rfl⟩,fun C hC => ⟨?_,ht C hC⟩,
    fun V _ => path_pure K V,fun _ _ V hv => path_minor K V hv,hr⟩
  intro y
  have h0 : choiOp (0:Mat D) ≤ C := by
    rw [show choiOp (0:Mat D) = 0 by
      ext
      simp [choiOp,choiKet,vecMulVec_apply]]
    exact hC.1.nonneg
  exact (sq_nonneg _).trans (path_minor K _ h0 y)

#print axioms path_pure
#print axioms path_minor
#print axioms graph
end Noise
end Phase.Certification.Integrated
