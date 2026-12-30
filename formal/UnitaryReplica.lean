import UnitaryRecycled

/-!
# Reproducing a prescribed law with a deterministic quantum register
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {p r h m : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
    {q : Fin h → ℝ} {R : Matrix (Fin r) (Fin h) ℝ} {G : Matrix (Fin h) (Fin p) ℝ}

open QuantumLearning.CombFactor

variable {n : Type} [Fintype n] [DecidableEq n]
  {A : Option (Fin p) → Mat n} {U : (Fin p → ℝ) → Mat n} {ρ : Mat n}
  {L : Matrix (Fin h) (Option (Fin p)) ℂ}

/-- A single fixed encoder W and an orthogonal-column readout M.
The memory is vacuum plus precisely the independent label derivatives. -/
def Replicates (U : (Fin p → ℝ) → Mat n) (m r : ℕ) (q : Fin h → ℝ)
    (G : Matrix (Fin h) (Fin p) ℝ) : Prop :=
  ∃ (W : Matrix (n × PureAux n r p) (Direction r) ℂ)
    (D : Matrix (Fin r) (Fin p) ℝ) (M : Matrix (Fin h) (Direction r) ℝ),
    Wᴴ * W = 1 ∧ Adapted (controlledGate W U) D ∧ Mᵀ * M = 1 ∧
      Matches q G (repeatedLaw (controlledGate W U) M m)

theorem Feasible.replicate (hf : Feasible m A G (indicatorCov q) ρ L)
    (hu : Sensor U A) (hn : ∀ w, 0 ≤ q w) (hq : ∑ w, q w = 1) (hr : G.rank = r) :
    Replicates U m r q G := by
  obtain ⟨R,hv,hg⟩ := hf.canonical hr
  have hz := hf.mix R
  rw [hv] at hz
  let Z := R.map Complex.ofReal * L
  obtain ⟨C,W,_,hw,h0,hs⟩ := hz.pure_coords hu.nominal_unitary
  let D := Matrix.of fun a i => (Z a (some i)).re
  have hk : Adapted (controlledGate W U) D := by
    refine ⟨gate_unit hw (hu.unitary 0),
      fun θ => gate_short hw (hu.unitary 0) (hu.unitary θ),?_⟩
    intro i
    refine ⟨gate W (U 0) (A (some i)),fun a b => gate_diff hu W a b i,gate_phase hu hw i,?_⟩
    intro a
    have he := gate_column hu.nominal_unitary h0 (A (some i))
    rw [hu.nominal]
    exact congrArg Complex.re ((congrFun he (some a)).trans (hs a (some i)))
  have hh : ((2:ℝ)*m) • D = R*G := by
    ext a i
    exact hz.gain a i
  refine ⟨W,D,_,hw,hk,rows_orthogonal hn hq hv,?_⟩
  have hm := hk.match_law hn hq hv m
  rwa [hh,hg] at hm

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.Feasible.replicate

