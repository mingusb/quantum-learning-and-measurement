import LearnBridgeDarkAssembly

/-!
# Only one noisy bit is returned by each two- or four-level probe
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0:ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

open Fleet

inductive Hardware (ι : Type) [Fintype ι] (M G : ℝ) (B : BinaryDevice) :
    ∀ (X : Type) [Fintype X], (Spectrum ι M → Law X) → Prop
  | mixed {α I : Type} [Fintype α] [DecidableEq α] [Fintype I]
      (small : Fintype.card α ≤ 4) (Q : Law I) (test : I → Setup ι α G)
      (physical : ∀ i, Wick.During.Recorded G (id : Spectrum ι M → Spectrum ι M)
        (fun P => (test i).reports P))
      (L : Spectrum ι M → Law Bool)
      (h : ∀ P f, (L P).avg f = Q.avg fun i => (B.noisy
        (coin ⟨(test i).probability P,(test i).nonneg_probability P,
          (test i).probability_le P⟩)).avg f) :
      Hardware ι M G B Bool L

def solo : Law Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩

theorem allowed_read (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (z : Menu ι) :
    Hardware ι M G B Bool (fun P => coin (seen B (ideal T P n z))) := by
  refine .mixed (α := Bool × Bool) (by simp) solo
    (fun _ => T.test (signed n z.1) z.2)
    (fun _ => Setup.recorded _ id) _ ?_
  intro P f
  rw [seen_channel,Law.const]
  rfl

variable [Nonempty ι]

theorem allowed_pilot (ι : Type) [Fintype ι] [Nonempty ι]
    (B : BinaryDevice) (T : Tuning M G) (n : ℤ) :
    Hardware ι M G B Bool (fun P => coin (pilot B T P n)) :=
  .mixed (α := Bool) (by simp) (Tuning.choice ι) (T.scout n)
    (fun _ => Setup.recorded _ id) _ (fun P f => pilot_law B T P n f)

theorem repeated {Z : Type} {S : Info.Menu Z} {L : Z → Law Bool}
    (h : S Bool L) (k : ℕ) :
    Routine S 1 (fun z f => (iid (L z) k).avg fun w => f w k) := by
  have he := Routine.bits (S := S) (fun _ : Fin k => L) (fun _ => h)
  simp only [Fintype.card_fin] at he
  exact he

theorem one_batch (ι : Type) [Fintype ι] (B : BinaryDevice) (T : Tuning M G)
    (n : ℤ) (k : ℕ) :
    Routine (Hardware ι M G B) 1 (fun P f =>
      (observe B T P n k).avg fun y => f y (width ι * k)) := by
  have he := Routine.stocks (U := fun _ : Menu ι => Outcomes k) (fun _ _ => false)
    (fun z P => shots B (ideal T P n z) k) (fun _ => k)
    (fun z => repeated (allowed_read B T n z) k)
  simp only [sum_const,card_univ,smul_eq_mul] at he
  exact he

#print axioms allowed_read
#print axioms allowed_pilot
#print axioms one_batch

end Dark
end QuantumLearning.Stationary
