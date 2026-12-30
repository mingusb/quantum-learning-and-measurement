import ResetBridgeOutputPhysical
import StopBridgeOpen
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable [DecidableEq ι]
variable {cap : ℕ → ℕ} {S : Schedule n a (a × n × n) m} [Nonempty a]

def responseAt (S : Schedule n a b m) (f : (Fin p → ℝ) → Mat n) (θ : Fin p → ℝ) :=
  S (fun _ => f θ)

omit [Nonempty a] in
theorem Broad.boundedRuns {F : Schedule n a b m} (hs : Broad n b cap F)
    (hb : Bounded budget m cap) :
    ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω m), Runs n b budget R ∧ result R = F := by
  obtain ⟨ω,_,R,hr,he⟩ := hs.finite
  exact ⟨ω,inferInstance,R,hr.runs hb,he⟩

theorem robust [Nonempty ι] (hs : Suitable C H) (u : ι ↪ Fin p)
    (hr : Broad n (a × n × n) cap S) (hb : Bounded budget m cap) :
    let P := attach a C
    let W := Probes.directions a C H
    let F := responseAt S (sensor u H)
    let r := evaluation P P (F 0)
    let τ := deficit P W budget
    r ∈ Set.Icc (0 : ℝ) 1 ∧
    ((Fintype.card a * (Fintype.card ι + 1) - budget : ℕ) : ℝ) /
      (2 * Fintype.card a) ≤ τ ∧
    localScore P W u F ≤ (m : ℝ) * Fintype.card ι - 1/2 * ((m : ℝ)-1) * r * τ +
      m * Real.sqrt (2 * (1-r) * Fintype.card ι) := by
  obtain ⟨ω,_,R,hR,rfl⟩ := hr.boundedRuns hb
  exact hs.robust u hR

theorem stable [Nonempty ι] (hs : Suitable C H) (u : ι ↪ Fin p)
    (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] (hm : 2 ≤ m) :
    ∃ V : Set (Jet a (a × n × n) ι), IsOpen V ∧ jet u (desired a m C u H) ∈ V ∧
      ∀ (budget : ℕ) (cap : ℕ → ℕ) (S : Schedule n a (a × n × n) m),
        Bounded budget m cap → Broad n (a × n × n) cap S →
        jet u (responseAt S (sensor u H)) ∈ V → Fintype.card a * (Fintype.card ι + 1) ≤ budget := by
  obtain ⟨V,hv,he,ht⟩ := hs.neighborhood u a hm
  refine ⟨V,hv,he,?_⟩
  intro budget cap S hb hr hx
  obtain ⟨ω,_,R,hR,rfl⟩ := hr.boundedRuns hb
  exact ht ω R budget hR hx

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Broad.boundedRuns
#print axioms QuantumLearning.Reset.Output.robust
#print axioms QuantumLearning.Reset.Output.stable
