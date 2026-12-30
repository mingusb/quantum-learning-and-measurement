import CombFactorFlags

/-!
# Compiling every turn of an analytic device

A plan fixes all common isometries, pulse directions and auxiliary
directions. Only the real cutoff changes along its sequence of devices.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder

variable {P : List Port} {G : Register} {κ : ℝ} {c : Circuit P}

abbrev TurnProgram (p : Port) (P : List Port) :=
  PulseGate (p.input × history P) (p.output × history (p :: P))

inductive Plan (κ : ℝ) : {P : List Port} → Circuit P → Type 1 where
  | start : Plan κ .start
  | add {P : List Port} {p : Port} {pre : Circuit P} {U : Gate p P}
      (old : Plan κ pre) (g : TurnProgram p P) (h : g.Implements κ U)
      (aux : p.output × history (p :: P)) : Plan κ (.add p pre U)

theorem history_nonempty (P : List Port) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    Nonempty (history P) := by
  induction P with
  | nil => exact ⟨()⟩
  | cons p P ih =>
    change Fintype.card p.input * inputDim P ≠ 0 at ha
    change Fintype.card p.output * outputDim P ≠ 0 at ho
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp ha).1)
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp ho).1)
    obtain ⟨r⟩ := ih (mul_ne_zero_iff.mp ha).2 (mul_ne_zero_iff.mp ho).2
    exact ⟨b,a,r⟩

theorem compile (hk : 0 < κ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) (hc : c.Inner) :
    Nonempty (Plan κ c) := by
  induction c with
  | start => exact ⟨.start⟩
  | @add P p pre U ih =>
    obtain ⟨r⟩ := history_nonempty (p :: P) ha ho
    change Fintype.card p.input * inputDim P ≠ 0 at ha
    change Fintype.card p.output * outputDim P ≠ 0 at ho
    rw [Circuit.Inner] at hc
    obtain ⟨old⟩ := ih (mul_ne_zero_iff.mp ha).2 (mul_ne_zero_iff.mp ho).2 hc.1
    obtain ⟨g, hg⟩ := compile_gate hk hc.2.1 hc.2.2
    exact ⟨Plan.add old g hg (r.1, r)⟩

def PulseGate.cut {A B : Type} [Fintype A] [Fintype B] (g : PulseGate A B) (b : B)
    (n : ℕ) : LiveGate A B :=
  ⟨g, b, n, Nat.cast_nonneg _⟩

def Plan.build : {P : List Port} → {c : Circuit P} → Plan κ c → ℕ → Apparatus P
  | _, _, .start, _ => .start
  | _, _, .add old g _ b, n => .add _ (old.build n) (g.cut b n)

theorem PulseGate.Implements.rest {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {g : PulseGate A B} {U : ℂ → Matrix B A ℂ}
    (h : g.Implements κ U) (b : B) (n : ℕ) :
    (g.cut b n).branch κ false 1 = U 1 := by
  ext i j
  rw [LiveGate.branch_reference, show (g.cut b n).program = g from rfl,
    h.reference, act_basisKet]
  rfl

theorem Plan.rest_eq (q : Plan κ c) (n : ℕ) :
    ((q.build n).rest κ).amplitude 1 = c.amplitude 1 := by
  induction q with
  | start => rfl
  | add old g h b ih =>
    simp only [build, Apparatus.rest, Circuit.amplitude, ih, h.rest b n]

theorem Plan.tester_reference (q : Plan κ c) (n : ℕ) (t : Tester P G) :
    t.run ((q.build n).rest κ) 1 = t.run c 1 := by
  rw [t.run_eq, t.run_eq, q.rest_eq]

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.compile
#print axioms QuantumLearning.CombFactor.Plan.tester_reference

