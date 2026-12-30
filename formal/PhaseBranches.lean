import PhaseDevice
import PhaseSandwich

/-!
# A controlled pair of purified causal testers

The two branches only use ordinary tester isometries. The choice of the
final isometries realizes any admissible cross block, including on
rank-deficient devices. The identity is on the actual output amplitudes,
after physically interacting with any sequence of device isometries.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker


variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Twin (A : Type) := A ⊕ A

theorem twinGram {F G Z : Phase.Mat A}
    (hb : (fromBlocks F Z Zᴴ G).PosSemidef) (d : ℕ) :
    ∃ X Y : Matrix (Twin A) A ℂ, Xᴴ * X = (d : ℂ) • F ∧
      Yᴴ * Y = (d : ℂ) • G ∧ Xᴴ * Y = (d : ℂ) • Z := by
  obtain ⟨R,hr⟩ := constant_square (hb.smul (show 0 ≤ (d : ℂ) by positivity))
  refine ⟨(R.submatrix Sum.inl id)ᴴ, (R.submatrix Sum.inr id)ᴴ, ?_, ?_, ?_⟩
  · ext i j
    rw [conjTranspose_conjTranspose]
    exact congrArg (fun Q => Q (Sum.inl i) (Sum.inl j)) hr
  · ext i j
    rw [conjTranspose_conjTranspose]
    exact congrArg (fun Q => Q (Sum.inr i) (Sum.inr j)) hr
  · ext i j
    rw [conjTranspose_conjTranspose]
    exact congrArg (fun Q => Q (Sum.inl i) (Sum.inr j)) hr

def twinPad (A : Type) [DecidableEq A] : Matrix (Twin A) A ℂ :=
  fromRows 1 0

theorem twinPad_isometric : Isometric (twinPad A) := by
  simp [twinPad, Isometric, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]

variable {P : List Port}

structure Arm (P : List Port) where
  t : Tester P (history P)
  finalMap : Matrix (Twin (history P)) (history P) ℂ
  finalIso : Isometric finalMap

def Arm.wires (a : Arm P) := a.finalMap * a.t.wires

def Arm.state (a : Arm P) (c : Circuit P) (z : ℂ) := a.finalMap * a.t.run c z

theorem Arm.state_eq (a : Arm P) (c : Circuit P) (z : ℂ) :
    a.state c z = a.wires * c.amplitude z := by
  rw [state, wires, Tester.run_eq, Matrix.mul_assoc]

theorem arm_realized {X : Matrix (Twin (history P)) (history P) ℂ} {F : Sq P ℂ}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hf : Phase.tester (portSpace P) F)
    (h : Xᴴ * X = (outputDim P : ℂ) • F) : ∃ a : Arm P, a.wires = X := by
  obtain ⟨t,ht⟩ := portTester_realized ha ho hf
  obtain ⟨U,hu,he⟩ := gramIsoEmbedding t.wires X (twinPad _) twinPad_isometric
    (ht.trans h.symm)
  exact ⟨⟨t,U,hu⟩,he⟩

theorem arms_realized {Z : Sq P ℂ} (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (hz : Phase.cross (portSpace P) Z) :
    ∃ a b : Arm P, a.wiresᴴ * b.wires = (outputDim P : ℂ) • Z := by
  obtain ⟨F,G,hf,hg,hb⟩ := hz
  obtain ⟨X,Y,hx,hy,he⟩ := twinGram hb (outputDim P)
  obtain ⟨a,he1⟩ := arm_realized ha ho hf hx
  obtain ⟨b,he2⟩ := arm_realized ha ho hg hy
  exact ⟨a,b,by rw [he1,he2,he]⟩

theorem Arm.coherence {a b : Arm P} {Z : Sq P ℂ}
    (h : a.wiresᴴ * b.wires = (outputDim P : ℂ) • Z) (c : Circuit P) (z : ℂ) :
    overlap (a.state c z) (b.state c z) = trace (c.scaled z * Z) := by
  rw [state_eq, state_eq, overlap, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.wiresᴴ,
    h, Circuit.scaled, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, trace_smul, trace_mul_comm _ (_ * _), Matrix.mul_assoc, trace_mul_comm Z]


theorem Circuit.tested {G : Register} (t : Tester P G) (c : Circuit P) (z : ℂ)
    (hc : c.ValidAt z) :
    trace (t.F * (c.amplitude z * (c.amplitude z)ᴴ)) = 1 := by
  induction t with
  | start =>
    cases c
    simp [Tester.F, Tester.wires, Circuit.amplitude, trace_one, trivialReg]
  | add p E old T ht ih =>
    cases c with
    | add _ pre U =>
      simp only [Tester.F, Tester.wires, Circuit.amplitude]
      rw [normalization_step old.wires T ht _ _ (assemble_causal _ _ hc.2)]
      exact ih pre hc.1

theorem Arm.unit {c : Circuit P} {z : ℂ} (a : Arm P) (hc : c.ValidAt z) :
    overlap (a.state c z) (a.state c z) = 1 := by
  rw [state, overlap_iso _ a.finalIso, Tester.pairing, Matrix.mul_assoc, Circuit.tested _ _ _ hc]

theorem Tester.portTester {G : Register} (t : Tester P G) (ha : inputDim P ≠ 0)
    (ho : outputDim P ≠ 0) :
    Phase.tester (portSpace P) ((outputDim P : ℂ)⁻¹ • t.F) := by
  refine ⟨t.positive.smul (by positivity),fun X hx => ?_⟩
  obtain ⟨c,hc⟩ := portProcess_realized ha ho hx
  obtain ⟨hu,he⟩ := hc 1
  rw [← he, Circuit.scaled, trace_mul_comm, Matrix.smul_mul, Matrix.mul_smul,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr ho), Circuit.tested _ _ _ hu]

theorem portTester_iff (F : Sq P ℂ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    Phase.tester (portSpace P) F ↔ (outputDim P : ℂ) • F ∈ testers P := by
  refine ⟨fun hf => (tester_iff_feasible ha).mpr (portTester_feasible ho hf),?_⟩
  intro h
  obtain ⟨t,ht⟩ := feasible_tester ha ((tester_iff_feasible ha).mp h)
  have hf := t.portTester ha ho
  rwa [ht, inv_smul_smul₀ (Nat.cast_ne_zero.mpr ho)] at hf

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.portTester_iff
#print axioms QuantumLearning.CombFactor.Arm.unit

#print axioms QuantumLearning.CombFactor.arms_realized
#print axioms QuantumLearning.CombFactor.Arm.coherence

