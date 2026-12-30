import CombFactorFrequency
import CombFactorMinimax

/-!
# Serial finite-time apparatus

Each turn emits its physical output and appends one flag to the private
environment. Earlier flags are carried by identities. The row and column
indices of the Choi amplitude keep them separate from the working memory.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix ComplexOrder Topology ComplexConjugate InnerProductSpace

variable {A B E : Type} [Fintype A] [Fintype B]

variable {R D H F : Type}

def leaveFlags (F : Type) [DecidableEq F] (U : Matrix ((B × D) × Bool) (A × R) ℂ) :
    Matrix (B × D × Bool × F) (A × R × F) ℂ :=
  Matrix.of fun b a => if b.2.2.2 = a.2.2 then U ((b.1,b.2.1),b.2.2.1) (a.1,a.2.1) else 0

omit [Fintype A] in
theorem leaveFlags_isometric (F : Type) [Fintype F] [DecidableEq F]
    [Fintype D] [DecidableEq A] [DecidableEq R]
    (U : Matrix ((B × D) × Bool) (A × R) ℂ) (h : Isometric U) :
    Isometric (leaveFlags F U) := by
  ext ⟨a,r,f⟩ ⟨a',r',f'⟩
  have he := congrArg (fun M : Matrix (A × R) (A × R) ℂ => M (a,r) (a',r')) h
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] at he
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
    leaveFlags, Matrix.of_apply]
  by_cases hf : f = f'
  · subst f'
    simpa using he
  · simp [hf, Ne.symm hf]

omit [Fintype B] in
theorem assemble_flags [Fintype R] [Fintype F] [DecidableEq F] [DecidableEq A]
    (W : Matrix H (R × F) ℂ) (U : Matrix ((B × D) × Bool) (A × R) ℂ)
    (b : B) (a : A) (h : H) (d : D) (e : Bool) (f : F) :
    assemble W (leaveFlags F U) (b,a,h) (d,e,f) =
      ∑ r, W h (r,f) * U ((b,d),e) (a,r) := by
  rw [assemble_apply, Fintype.sum_prod_type]
  simp [leaveFlags]

abbrev flags : List Port → Register :=
  List.rec trivialReg (fun _ _ h => pairReg (⟨Bool⟩ : Register) h)

def clean : (P : List Port) → flags P
  | [] => ()
  | _ :: P => (false, clean P)

abbrev TimedTurn (p : Port) (P : List Port) :=
  LiveGate (p.input × history P) (p.output × history (p :: P))

inductive Apparatus : List Port → Type 1 where
  | start : Apparatus []
  | add {P : List Port} (p : Port) (pre : Apparatus P) (u : TimedTurn p P) : Apparatus (p :: P)

variable {P : List Port} {G : Register}

/-- The full realization, including all auxiliary flags as extra columns. -/
def Apparatus.amplitude (κ : ℝ) : {P : List Port} → Apparatus P →
    ℂ → Matrix (history P) (history P × flags P) ℂ
  | _, .start => fun _ => Matrix.of (fun _ _ => 1)
  | _, .add _ pre u => fun z =>
      assemble (pre.amplitude κ z) (leaveFlags _ (u.full κ z))

def Apparatus.response (κ : ℝ) : {P : List Port} → Apparatus P → Response P
  | _, .start => .start
  | _, .add p pre u => .add p (pre.response κ) (fun z =>
      (Apparatus.add p pre u).amplitude κ z * ((Apparatus.add p pre u).amplitude κ z)ᴴ)

theorem Apparatus.response_top (d : Apparatus P) (κ : ℝ) (z : ℂ) :
    (d.response κ).top z = d.amplitude κ z * (d.amplitude κ z)ᴴ := by
  cases d with
  | start =>
    ext i j
    simp [response, Response.top, amplitude, Matrix.mul_apply, flags, history, trivialReg]
  | add => rfl

theorem Apparatus.causal (d : Apparatus P) (κ : ℝ) : (d.response κ).Causal := by
  induction d with
  | start => trivial
  | add p pre u ih =>
    refine ⟨ih, ?_⟩
    intro z _
    rw [pre.response_top]
    exact assemble_causal _ _ (leaveFlags_isometric _ _ (u.full_isometric κ z))

theorem Apparatus.positive (d : Apparatus P) (κ : ℝ) (z : ℂ) :
    ((d.response κ).top z).PosSemidef := by
  rw [d.response_top]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The reference circuit uses the freely applied isometries and the
clean flag only. The auxiliary levels start unoccupied. -/
def Apparatus.rest (κ : ℝ) : {P : List Port} → Apparatus P → Circuit P
  | _, .start => .start
  | _, .add p pre u => .add p (pre.rest κ) (fun _ => u.branch κ false 1)

theorem Apparatus.rest_inner (d : Apparatus P) (κ : ℝ) : (d.rest κ).Inner := by
  induction d with
  | start => trivial
  | add p pre u ih =>
    exact ⟨ih, fun i j => ⟨Polynomial.C (u.branch κ false 1 i j), 1, by simp, by simp⟩,
      fun _ _ => u.reference_isometric κ⟩

/-- The actual energy of each finite experiment is summed over retained
tester coordinates. -/
def Tester.charge (κ : ℝ) : {P : List Port} → {G : Register} →
    Tester P G → Apparatus P → ℝ
  | _, _, .start, .start => 0
  | _, _, .add _ _ old T _, .add _ pre u =>
      old.charge κ pre +
        ∑ e, u.energy (ketColumn (incoming T (old.run (pre.rest κ) 1)) e)

end QuantumLearning.CombFactor

#print axioms QuantumLearning.CombFactor.Apparatus.causal
#print axioms QuantumLearning.CombFactor.Apparatus.positive
#print axioms QuantumLearning.CombFactor.Apparatus.rest_inner

