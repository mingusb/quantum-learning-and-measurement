import ResetBridgeRecordRaw
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Reuse.Records
open QuantumLearning.StopBridge
open MeasureTheory

variable {α β ι Ω E I J : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ι] [Fintype Ω] [Fintype J]
variable {B : Declared.Blocks I E} {S : Set (List I)} {D : Set E}
variable {U : Ω → E → Mat α →ₗ[ℝ] ℝ} {P : Ω → E → ℝ}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
variable {A : Y → Type} [∀ y, Fintype (A y)] [∀ y, DecidableEq (A y)]
variable {C : ∀ y, Operation α (A y)}
open Precision Fit

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Z : Mat n}
variable {L : Set (List ℕ)} {l : List ℕ} {Q : Ω → Mat n → ℝ}
variable {N R m k : ℕ} {ε ξ w : ℝ}
open Compete

variable {G : Batch n k → Y → ℝ} {c : Y → ℕ} {H : Mat n → ℝ}

namespace RawTest
variable (M : RawTest V k Y)

omit [Nonempty n] in
theorem ae_single {r : ℕ} {X : Mat (Fin k → n)} (h : X ∈ delta V k r) :
    ∀ᵐ y ∂M.law.reference, M.used y = r → rp (M.law.density y) X = 0 := by
  apply (ae_restrict_iff' (M.level r)).mp
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ => 0)
    (M.read_integrable X).integrableOn (integrable_const _) ?_
  intro s hs _
  rw [Measure.restrict_restrict hs,M.law.read X (hs.inter (M.level r)),integral_zero]
  exact M.vanish h (hs.inter (M.level r)) (fun _ hy => hy.2)

omit [Nonempty n] in
theorem ae_level (r : ℕ) :
    ∀ᵐ y ∂M.law.reference, M.used y = r →
      ∀ X ∈ delta V k r, rp (M.law.density y) X = 0 := by
  obtain ⟨B,hB,he,hl⟩ := exists_linearIndependent ℝ (delta V k r)
  let _ := hl.finite
  have hh : ∀ᵐ y ∂M.law.reference, ∀ b : B, M.used y = r →
      rp (M.law.density y) b.val = 0 :=
    ae_all_iff.mpr fun b => M.ae_single (hB b.prop)
  filter_upwards [hh] with y hy
  intro hr X hx
  have ht : Submodule.span ℝ (delta V k r) ≤ LinearMap.ker (pairMap (M.law.density y)) := by
    rw [← he,Submodule.span_le]
    exact fun b hb => hy ⟨b,hb⟩ hr
  exact ht (Submodule.subset_span hx)

def Silent (V : Submodule ℝ (Mat n)) (k r : ℕ) (H : Mat (Fin k → n)) :=
  ∀ X ∈ delta V k r, rp H X = 0

omit [Nonempty n] in
theorem ae_silent :
    ∀ᵐ y ∂M.law.reference, Silent V k (M.used y) (M.law.density y) := by
  have hh := ae_all_iff.mpr (fun r => M.ae_level r)
  filter_upwards [hh] with y hy
  exact hy _ rfl

omit [Nonempty n] in
lemma silent_response {r : ℕ} {H : Mat (Fin k → n)} (h : Silent V k r H)
    {T S : Batch n k} (ht : ∀ i, proc V (T i)) (hs : ∀ i, proc V (S i))
    (he : ∀ i : Fin k, i.val < r → T i = S i) :
    rp H (tensor T) = rp H (tensor S) := by
  have hh := h _ ⟨T,S,ht,hs,he,rfl⟩
  change pairMap H (tensor T - tensor S) = 0 at hh
  rw [map_sub] at hh
  exact sub_eq_zero.mp hh

end RawTest

end QuantumLearning.Reset.Reuse.Records

#print axioms QuantumLearning.Reset.Reuse.Records.RawTest.ae_level
#print axioms QuantumLearning.Reset.Reuse.Records.RawTest.ae_silent
#print axioms QuantumLearning.Reset.Reuse.Records.RawTest.silent_response
