import GatePairComparison
import GatePairLower
import GatePairSplit

/-!
# Exact causal realization and simulation of positive block tests

At a call the encoder and decoder are fixed isometries. The decoder
returns one qubit and a disposable environment. A binary isometry on
that qubit produces the stopping and continuing components. Its output
on continuation is precisely the input specified for the next call.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

abbrev Waste (n : Type) := Work n ⊕ Bool

structure Stage (n : Type) [Fintype n] [DecidableEq n] where
  encode : Matrix (Work n) Bool ℂ
  decode : Matrix (Bool × Waste n) (Work n) ℂ
  split : Read
  input_iso : encodeᴴ * encode = 1
  output_iso : decodeᴴ * decode = 1
  label_iso : splitᴴ * split = 1

section Local

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Gate application and decoding before the classical duration readout. -/
def Stage.run (M : Stage n) (A : Mat n) (x : Ket Bool) :=
  act M.decode (act (extended A) (act M.encode x))

def Stage.Realizes (M : Stage n) (U : Gate n) (G P Q : Gram) : Prop :=
  ∀ s, ∃ (z : Ket Bool) (e : Ket (Waste n)), ‖e‖ = 1 ∧
    M.run (U.select s) (G.state s) = tensorKet z e ∧
    act M.split z = join (P.state s) (Q.state s)

theorem assemble [Nonempty n] (U : Gate n) (G P Q : Gram) {R : Read}
    (hR : Rᴴ * R = 1)
    (hr : ∀ s, act R ((G.step U.angle).state s) = join (P.state s) (Q.state s)) :
    ∃ M : Stage n, M.split = R ∧ M.Realizes U G P Q := by
  obtain ⟨A,hA,he⟩ := U.attain G
  have h : Simulates (U.call A G) (G.step U.angle).state := by
    apply simulate
    rw [he,record,(G.step U.angle).code.pair_eq]
    exact Gram.Covers.refl _
  obtain ⟨D,e,hd,hen,he'⟩ := h
  exact ⟨⟨A,D,R,hA,hd,hR⟩,rfl,fun s => ⟨_,e s,hen s,he' s,hr s⟩⟩

end Local

variable {L : ℕ} {n m : Fin L → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Fintype (m i)]
    {U : ∀ i, Gate (n i)} {T : ∀ t, Mat (Prefix n t)}
    {B : ∀ t, Matrix (m t) (Prefix n t) ℂ} {allowed : Fin L → Prop}
variable [∀ i, Nonempty (n i)]

/-- All stages can be fixed before the first call. -/
structure Circuit (U : ∀ i, Gate (n i)) (p : Plan (angles U) allowed) where
  stage : ∀ j, Stage (n j)
  realizes : ∀ j, (stage j).Realizes (U j) (p.live j.castSucc) (p.stop j) (p.live j.succ)
  forbidden : ∀ j, ¬ allowed j → (stage j).split = goOn
  force : ∀ j, Final allowed j → (stage j).split = endNow

theorem Plan.realizable (p : Plan (angles U) allowed) : Nonempty (Circuit U p) := by
  choose R hR hr hf hh using p.splitter
  choose M hM hm using fun j => assemble (U j) (p.live j.castSucc)
    (p.stop j) (p.live j.succ) (hR j) (hr j)
  exact ⟨⟨M,hm,fun j hj => (hM j).trans (hf j hj),fun j hj => (hM j).trans (hh j hj)⟩⟩

/-- Every duration output of the original test is recovered by a
fixed final isometry and a partial trace, for both assignments. -/
theorem Test.factor_simulation [∀ i, DecidableEq (m i)] [∀ i, Nonempty (m i)]
    (h : Test allowed T) (hb : ∀ t, (B t)ᴴ * B t = T t) (U : ∀ i, Gate (n i)) :
    ∃ p : Plan (angles U) allowed, Nonempty (Circuit U p) ∧
      ∀ j, Simulates (p.stop j).state (fun s => output B (fun i => (U i).select s) j) := by
  obtain ⟨p,hp⟩ := h.simulated hb U
  refine ⟨p,p.realizable,fun j => simulate ?_⟩
  rw [record,(p.stop j).code.pair_eq]
  exact hp j

theorem Test.canonical (h : Test allowed T) (U : ∀ i, Gate (n i)) :
    ∃ p : Plan (angles U) allowed, Nonempty (Circuit U p) ∧
      ∀ j, Simulates (p.stop j).state (fun s =>
        output (fun t => CFC.sqrt (T t)) (fun i => (U i).select s) j) := by
  apply h.factor_simulation _ U
  intro t
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T t))).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self _ (h.positive t).nonneg

end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.assemble
#print axioms QuantumLearning.GatePair.Plan.realizable
#print axioms QuantumLearning.GatePair.Test.factor_simulation
#print axioms QuantumLearning.GatePair.Test.canonical
