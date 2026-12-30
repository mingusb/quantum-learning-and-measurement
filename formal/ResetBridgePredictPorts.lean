import ResetBridgePredictSingle
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}
open QuantumLearning.CombFactor
variable {p : List Port} {g : Register} {x y : Sq p ℂ} {c c' : Circuit p} {z z' : ℂ}

def terminal (T : Tester p g) (x : Sq p ℂ) :=
  Ports.normalizedWires T * x * (Ports.normalizedWires T)ᴴ

theorem terminal_eq (ho : outputDim p ≠ 0) (T : Tester p g) (c : Circuit p) (z : ℂ) :
    terminal T (c.scaled z) = T.run c z * (T.run c z)ᴴ :=
  Ports.output_eq T ho c z

theorem terminal_readable (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0) (T : Tester p g) :
    Readable (single (portSpace p)) (terminal T) := by
  intro Ω _ H hh
  obtain ⟨hp,ht⟩ := Ports.tester_output T ha ho hh.positive hh.total
  refine ⟨_,hp,ht,?_⟩
  funext y x
  rw [terminal,Ports.readout,rp,rp,← Matrix.mul_assoc (H y),trace_mul_cycle (H y)]
  simp only [Matrix.mul_assoc]

theorem realizable (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    {Q : Ω → Sq p ℂ → ℝ} :
    single (portSpace p) Ω Q ↔
      ∃ (T : Tester p (history p)) (E : Ω → Sq p ℂ), POVM E ∧
        Q = fun y x => rp (E y) (terminal T x) := by
  constructor
  · rintro ⟨H,hp,ht,rfl⟩
    obtain ⟨T,E,hf,he,rfl⟩ := (Ports.tester_iff ha ho).mp ⟨hp,ht⟩
    refine ⟨T,E,⟨hf,he⟩,?_⟩
    funext y x
    change rp (Ports.readout T (E y)) x = _
    rw [terminal,Ports.readout,rp,rp,← Matrix.mul_assoc (E y),trace_mul_cycle (E y)]
    simp only [Matrix.mul_assoc]
  rintro ⟨T,E,hp,rfl⟩
  exact terminal_readable ha ho T Ω E hp

theorem physical_contrast (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hx : proc (portSpace p) x) (hy : proc (portSpace p) y) :
    IsGreatest {d : ℝ | ∃ T : Tester p (history p),
      Block.Lower.traceNorm (terminal T y - terminal T x)/2 = d} (tAll (portSpace p) 1 x y) := by
  let _ := history_nonempty p ha ho
  have hv := portSpace_traceless p
  have hh := hy.1.isHermitian.sub hx.1.isHermitian
  constructor
  · obtain ⟨F,hf,he⟩ := (Testing.contrast_maximum hv hx hy).1
    obtain ⟨T,hT⟩ := Ports.filters ha ho hf
    exact ⟨T,by rw [terminal,terminal,← Matrix.sub_mul,← Matrix.mul_sub,
      Testing.output_invariant _ hh,hT]; exact he⟩
  rintro _ ⟨T,rfl⟩
  have hl : Accuracy (single (portSpace p)) x y (tAll (portSpace p) 1 x y) :=
    (single_iff hv hx hy).mpr le_rfl
  exact hl.quantum (terminal_readable ha ho T) ((hy.1.mul_mul_conjTranspose_same _).isHermitian.sub
    (hx.1.mul_mul_conjTranspose_same _).isHermitian)

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.terminal_eq
#print axioms QuantumLearning.Reset.CalibrationDecisions.terminal_readable
#print axioms QuantumLearning.Reset.CalibrationDecisions.realizable
#print axioms QuantumLearning.Reset.CalibrationDecisions.physical_contrast
