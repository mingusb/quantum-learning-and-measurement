import StopBridgeSlotMatch
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {U : Mat D} {F : Operation (Slots m D) (B × A)}

def testInput (B : Type) (X : Mat (A × R)) : Operation (B × A) (B × R) where
  toFun C := applyWith C X
  map_add' C E := by ext i j; simp [applyWith,add_mul,sum_add_distrib]
  map_smul' c C := by ext i j; simp [applyWith,Finset.mul_sum,mul_assoc]

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem through {H G : Mat D → Mat A} (h : Matches U H G) (T : Operation A B) :
    Matches U (T ∘ H) (T ∘ G) := by
  refine ⟨congrArg T h.1,?_⟩
  intro E _ _ x f hf hv hd
  obtain ⟨L,hl,hr⟩ := h.2 E x f hf hv hd
  let C := (LinearMap.toContinuousLinearMap T).restrictScalars ℝ
  exact ⟨_,C.hasFDerivAt.comp x hl,C.hasFDerivAt.comp x hr⟩

omit [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] in
theorem reference {H G : Mat D → Mat (B × A)} (h : Matches U H G) (X : Mat (A × R)) :
    Matches U (fun V => applyWith (H V) X) (fun V => applyWith (G V) X) :=
  through h (testInput B X)

omit [Fintype A] [DecidableEq B] in
theorem installed {S : Simulator D A B} (hS : S.transform = average U F) :
    S.install m U = effective U F := by
  funext V
  rw [Simulator.install,← S.linear,hS]
  rfl

theorem simultaneous {S : Simulator D A B} (hS : S.transform = average U F)
    (hm : 0 < m) (hu : Uᴴ * U = 1) :
    Matches U (S.install m U) (original F) ∧
    ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Mat (A × R)),
      Matches U (fun V => applyWith (S.install m U V) X)
        (fun V => applyWith (original F V) X) := by
  rw [installed hS]
  exact ⟨local_match hm hu F,fun _ _ _ X => reference (local_match hm hu F) X⟩

#print axioms through
#print axioms reference
#print axioms simultaneous
end Phase.Radius.Slot
