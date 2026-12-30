import LearnBridgeBranchRun

/-!
# Single coherent settings for a sequence of instruments and its event of interest
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

variable {l r b : ℝ} {ι : Type} [Fintype ι] {R U : ι → Type}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]

structure Dilation (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  R : Type
  G : Type
  [normR : NormedAddCommGroup R]
  [innerR : InnerProductSpace ℂ R]
  [completeR : CompleteSpace R]
  [finiteR : FiniteDimensional ℂ R]
  [normG : NormedAddCommGroup G]
  [innerG : InnerProductSpace ℂ G]
  embed : H →ₗᵢ[ℂ] R
  system : Bath R 1
  accept : R →L[ℂ] G
  small : ‖accept‖ ≤ 1

attribute [instance] Dilation.normR Dilation.innerR Dilation.completeR Dilation.finiteR
  Dilation.normG Dilation.innerG

def outgoing (M : Bath E a) (S : Bath H 1) (l r : ℝ) (v : Joint E H) :=
  evolve (interaction S M) l r v

namespace Dilation

def run (D : Dilation H) (M : Bath E a) (l r : ℝ) (v : Joint E H) :=
  ‖send D.accept (outgoing M D.system l r (send D.embed.toContinuousLinearMap v))‖^2

def single [CompleteSpace H] [FiniteDimensional ℂ H]
    (S : Bath H 1) (B : H →L[ℂ] G) (hb : ‖B‖ ≤ 1) : Dilation H where
  R := H
  G := G
  embed := LinearIsometry.id
  system := S
  accept := B
  small := hb

theorem single_run [CompleteSpace H] [FiniteDimensional ℂ H] (M : Bath E a)
    (S : Bath H 1) (B : H →L[ℂ] G) (hb : ‖B‖ ≤ 1) (v : Joint E H) :
    (single S B hb).run M l r v = ‖send B (outgoing M S l r v)‖^2 := by
  change ‖send B (outgoing M S l r (send (1:Op H) v))‖^2 = _
  rw [send_one]

def trial (D : Dilation H) {u : H} (hu : ‖u‖ = 1) : Trial where
  H := D.R
  G := D.G
  setting := ⟨{D.system with e := D.embed u, unit := (D.embed.norm_map _).trans hu},
    D.accept,D.small⟩

theorem trial_run (D : Dilation H) (M : Bath E a) {u : H} (hu : ‖u‖ = 1)
    (ha : 0 ≤ a) (hT : 0 ≤ T) :
    (D.trial hu).read T M = D.run M 0 T (atom M.e u) := by
  refine ((D.trial hu).setting.born_mass M ha hT).trans ?_
  rw [run,send_atom]
  rfl

#print axioms single_run
#print axioms trial_run

end Dilation
end Feedback
end QuantumLearning.Control
