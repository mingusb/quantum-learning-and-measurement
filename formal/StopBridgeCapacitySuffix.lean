import StopBridgeCapacityIgnore
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
/-- Every entry is now a call, including the final entry whose value
is irrelevant because its output can be measured immediately. -/
def Suffix (f : Θ → Mat D) (Ω : Type) [Fintype Ω] (ks : List ℕ)
    (X : Θ → Mat A) (P : Ω → Θ → ℝ) :=
  if ks = [] then ∃ H : Ω → Mat A, POVM H ∧ P = fun y θ => rp (H y) (X θ)
  else Plan f Ω ks.dropLast X P

theorem Suffix.stop (h : Suffix f Ω [] X P) :
    ∃ H : Ω → Mat A, POVM H ∧ P = fun y θ => rp (H y) (X θ) := by
  simpa [Suffix] using h

theorem Suffix.plan (h : Suffix f Ω ks X P) (hs : ks ≠ []) :
    Plan f Ω ks.dropLast X P := by simpa [Suffix,hs] using h

theorem suffix_call (h : Plan f Ω (k :: ks).dropLast X P) :
    Suffix f Ω (k :: ks) X P := by simpa [Suffix] using h

theorem Suffix.constant [Nonempty D] (f : Θ → Mat D) (X : Θ → Mat A)
    (ks : List ℕ) (b : Ω) :
    ∃ P, Suffix f Ω ks X P ∧ ∀ y, y ≠ b → ∀ θ, P y θ = 0 := by
  classical
  cases ks with
  | nil =>
    let H (y : Ω) : Mat A := if y = b then 1 else 0
    have hh : POVM H := by
      refine ⟨fun i => ?_,by simp [H]⟩
      unfold H
      split
      · exact .one
      exact .zero
    refine ⟨fun y θ => rp (H y) (X θ),?_,fun y hy θ => by simp [H,hy,rp]⟩
    rw [Suffix,ite_eq_left rfl]
    exact ⟨H,hh,rfl⟩
  | cons k ks =>
    obtain ⟨Q,hq,he⟩ := Capacity.ignore f (k::ks).dropLast X b
    exact ⟨Q,suffix_call hq,he⟩

#print axioms Suffix.stop
#print axioms Suffix.plan
#print axioms suffix_call
#print axioms Suffix.constant
end Phase.MemorySchedule.Capacity
