import StopBridgeSlotTester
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

variable {U : Mat D} {F : Operation (Slots m D) B} {H : B → Mat (Slots m D)}

variable {p : ℕ} {f : (Fin p → ℝ) → Mat D} {Z : Option (Fin p) → Mat D}

def read (b : B) : Mat B →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ b b))

def probabilities (S : Simulator D Unit B) (m : ℕ) (U V : Mat D) (b : B) :=
  read b (source (S.install m U V))

omit [DecidableEq D] in
theorem read_record (H : B → Mat (Slots m D)) (V : Mat D) (b : B) :
    read b (original (record H) V) = rp (H b) (copies m (choiOp V)) := by
  change (record H (copies m (choiOp V)) b b).re = _
  rw [record_apply,Matrix.diagonal_apply_eq]
  rfl

omit [DecidableEq B] in
theorem output (S : Simulator D Unit B) (m : ℕ) (hu : Uᴴ * U = 1)
    {V : Mat D} (hv : Vᴴ * V = 1) :
    (∀ b, 0 ≤ probabilities S m U V b) ∧ ∑ b, probabilities S m U V b = 1 := by
  obtain ⟨hp,ht⟩ := (S.install_valid m hu hv).state
  constructor
  · intro b
    have hh : 0 ≤ source (S.install m U V) b b := hp.diag_nonneg
    exact (Complex.nonneg_iff.mp hh).1
  have hh := congrArg Complex.re ht
  rw [Matrix.trace,Complex.re_sum,Complex.one_re] at hh
  exact hh

theorem read_match {G W : Mat D → Mat B} (h : Matches U G W)
    (hf : Sensor f Z) (hu : f 0 = U) (i : Fin p) (b : B) :
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => read b (G (f (Pi.single i t)))) d 0 ∧
      HasDerivAt (fun t : ℝ => read b (W (f (Pi.single i t)))) d 0 := by
  obtain ⟨L,hL,hR⟩ := h.2 ℝ 0 (fun t => f (Pi.single i t))
    (by rw [Pi.single_zero,hu]) (.of_forall fun _ => hf.unitary _) (hf.diff i).differentiableAt
  exact ⟨_,(read b).hasFDerivAt.comp_hasDerivAt 0 hL.hasDerivAt,
    (read b).hasFDerivAt.comp_hasDerivAt 0 hR.hasDerivAt⟩

#print axioms output
#print axioms read_match
end Phase.Radius.Slot
