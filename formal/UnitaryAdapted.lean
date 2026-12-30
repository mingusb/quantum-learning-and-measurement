import UnitaryGate

/-!
# The compressed unitary and all of its target coordinates
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open scoped Kronecker
open QuantumLearning.CombFactor

variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  {m p r h : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
  {ρ : Mat n} {G : Matrix (Fin r) (Fin p) ℝ} {L : Matrix (Fin r) (Option (Fin p)) ℂ}
  {W : Matrix (n × q) (Option (Fin r)) ℂ}

abbrev Direction (r : ℕ) := Option (Fin r)
abbrev MatrixPath (r p : ℕ) := (Fin p → ℝ) → Mat (Direction r)

/-- An actual contracted unitary, described by the real parts of the
first derivatives in the occupied column. -/
structure Adapted (K : MatrixPath r p) (D : Matrix (Fin r) (Fin p) ℝ) : Prop where
  nominal : K 0 = 1
  contraction : ∀ θ, (1 - (K θ)ᴴ * K θ).PosSemidef
  slopes : ∀ i, ∃ E : Mat (Direction r),
    (∀ a b, HasDerivAt (fun t : ℝ => K (Pi.single i t) a b) (E a b) 0) ∧
    (E none none).re = 0 ∧ ∀ a, (E (some a) none).re = D a i

def controlledGate (W : Matrix (n × q) (Direction r) ℂ)
    (F : (Fin p → ℝ) → Mat n) : MatrixPath r p :=
  fun θ => gate W (F 0) (F θ)

/-- Every feasible covariance induces an orthogonal coordinate sensor with
r active directions, even if the estimator has more than r outputs. -/
theorem Feasible.adapted {V : Matrix (Fin h) (Fin h) ℝ}
    {G : Matrix (Fin h) (Fin p) ℝ} {L : Matrix (Fin h) (Option (Fin p)) ℂ}
    (hf : Feasible m A G V ρ L) (hu : Sensor f A) (hr : G.rank = r) :
    ∃ (B : Matrix (Fin h) (Fin r) ℝ)
      (W : Matrix (n × PureAux n r p) (Direction r) ℂ)
      (D : Matrix (Fin r) (Fin p) ℝ),
      Wᴴ * W = 1 ∧ Adapted (controlledGate W f) D ∧
      B * (((2:ℝ)*m) • D) = G ∧ (V - B * Bᵀ).PosSemidef := by
  obtain ⟨J,B,Z,hz,hj,hv⟩ := hf.whiten hr
  obtain ⟨C,W,_,hw,h0,hs⟩ := hz.pure_coords hu.nominal_unitary
  let D := Matrix.of fun a i => (Z a (some i)).re
  refine ⟨B,W,D,hw,⟨gate_unit hw (hu.unitary 0),
    fun θ => gate_short hw (hu.unitary 0) (hu.unitary θ),?_⟩,?_,hv⟩
  · intro i
    refine ⟨gate W (f 0) (A (some i)),fun a b => gate_diff hu W a b i,gate_phase hu hw i,?_⟩
    intro a
    have he := gate_column hu.nominal_unitary h0 (A (some i))
    rw [hu.nominal]
    exact congrArg Complex.re ((congrFun he (some a)).trans (hs a (some i)))
  · have hj' : ((2:ℝ)*m) • D = J := by
      ext a i
      exact hz.gain a i
    rwa [hj']

end Phase.UnitaryMemory

#print axioms Phase.UnitaryMemory.Feasible.adapted

