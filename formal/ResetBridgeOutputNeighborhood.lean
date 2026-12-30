import ResetBridgeOutputInternal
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
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable {S : Schedule n a (a × n × n) m}

def coordinates (T : Operation a b) (D : Fin p → Operation a b) : Jet a b (Fin p) :=
  (picture T,fun i => picture (D i))

def chooseJet (u : ι ↪ Fin p) (J : Jet a b (Fin p)) : Jet a b ι :=
  (J.1,fun i => J.2 (u i))

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype ι] in
theorem choose_continuous (u : ι ↪ Fin p) :
    Continuous (chooseJet (a := a) (b := b) u) :=
  continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (u i)).comp continuous_snd)

omit [DecidableEq n] [Fintype n] [Fintype ι] [Fintype a] [Fintype b] [DecidableEq b] in
theorem response_jet {T : Operation a b} {S : Schedule n a b m}
    (hs : Local f T D (fun V => S (fun _ => V))) (u : ι ↪ Fin p) :
    jet u (responseAt S f) = chooseJet u (coordinates T D) :=
  Prod.ext hs.1 (funext fun i => (hs.2 (u i)).deriv)

theorem target_jet (a : Type) [Fintype a] [DecidableEq a] (m : ℕ)
    (C : Mat n) (u : ι ↪ Fin p) (H : ι → Mat n) :
    chooseJet u (coordinates (specimen a C) (changes a m C u H)) =
      jet u (desired a m C u H) := by
  simp only [chooseJet,coordinates,jet,specimen,changes,picture_decode]
  rw [show desired a m C u H 0 = outer (attach a C) (attach a C) by
    rw [desired,sensor_zero,target_one]]

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.choose_continuous
#print axioms QuantumLearning.Reset.Output.response_jet
#print axioms QuantumLearning.Reset.Output.target_jet
