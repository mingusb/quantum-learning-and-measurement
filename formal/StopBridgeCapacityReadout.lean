import StopBridgeCapacityRaw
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
open MeasurablePolicy MeasureTheory
open QuantumLearning.Reset.Reuse.Records
variable {M : Report (Entry D A)} {Q : M.events.X → Ω → Θ → ℝ}
omit [DecidableEq A] in
theorem readout_exists {H : Mat A} (h : H.PosSemidef) :
    ∃ T : Operation A Unit, T.pull 1 = H := by
  classical
  obtain ⟨W,hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose] at hw
  let K (i : A) : Matrix Unit A ℂ := Matrix.of fun _ j => W i j
  refine ⟨⟨A,inferInstance,K⟩,?_⟩
  change ∑ i, (K i)ᴴ * 1 * K i = H
  rw [hw]
  ext i j
  simp only [Matrix.mul_one,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_unique,
    Matrix.conjTranspose_apply,K,Matrix.of_apply]

def statistics (f : Θ → Mat D) (X : Θ → Mat A)
    (H : Ω → Mat (Entry D A)) (y : Ω) (θ : Θ) :=
  rp (H y) (source (f θ) (X θ))

theorem final_effects {H : Ω → Mat (Entry D A)}
    (hh : ∀ y, (H y).PosSemidef) (hc : Admissible (∑ y, H y)) :
    Plan f Ω [] X (statistics f X H) := by
  choose C he using fun y => readout_exists (hh y)
  have ht : Capacity.Normalized C := by simpa only [Capacity.Normalized,effect,he] using hc
  convert Plan.last (X:=X) ht using 1
  funext y θ
  simp only [finalLaw,evaluated,Operation.trace_push,he,statistics,rp]

theorem statistics_iff :
    Plan f Ω [] X P ↔ ∃ H : Ω → Mat (Entry D A), (∀ y, (H y).PosSemidef) ∧
      Admissible (∑ y, H y) ∧ P = statistics f X H := by
  constructor
  · intro h
    obtain ⟨C,hc,rfl⟩ := h.terminal
    refine ⟨fun y => (C y).pull 1,fun y => (C y).pull_psd .one,hc,?_⟩
    funext y θ
    simp only [finalLaw,evaluated,Operation.trace_push,statistics,rp]
  rintro ⟨H,hh,hc,rfl⟩
  exact final_effects hh hc

#print axioms readout_exists
#print axioms final_effects
#print axioms statistics_iff
end Phase.MemorySchedule.Capacity
