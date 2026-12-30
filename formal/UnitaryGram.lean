import PhaseMatrix

/-!
# Single-input Gram program for unitary sensing

The distinguished index `none` denotes the nominal unitary. Each `some i`
denotes its derivative in coordinate i. The upper-left block is a real
covariance matrix embedded entrywise into the complex field.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {n : Type} [Fintype n] {p r : ℕ}

/-- Gram matrix of the sensor outputs from a purification of ρ. -/
def Q (A : Option (Fin p) → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    Matrix (Option (Fin p)) (Option (Fin p)) ℂ :=
  Matrix.of fun i j => (ρ * (A i)ᴴ * A j).trace

@[simp] lemma Q_apply (A : Option (Fin p) → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (i j : Option (Fin p)) : Q A ρ i j = (ρ * (A i)ᴴ * A j).trace := rfl

/-- Feasibility at m calls with prescribed real response G and covariance V. -/
structure Feasible (m : ℕ) (A : Option (Fin p) → Matrix n n ℂ)
    (G : Matrix (Fin r) (Fin p) ℝ) (V : Matrix (Fin r) (Fin r) ℝ)
    (ρ : Matrix n n ℂ) (L : Matrix (Fin r) (Option (Fin p)) ℂ) : Prop where
  rho_psd : ρ.PosSemidef
  rho_trace : ρ.trace = 1
  gram : (fromBlocks (V.map Complex.ofReal) L Lᴴ (Q A ρ)).PosSemidef
  zero : ∀ a, L a none = 0
  gain : ∀ a i, 2 * (m : ℝ) * (L a (some i)).re = G a i

variable {m : ℕ} {A : Option (Fin p) → Matrix n n ℂ}
    {G : Matrix (Fin r) (Fin p) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
    {ρ : Matrix n n ℂ} {L : Matrix (Fin r) (Option (Fin p)) ℂ}

theorem Feasible.symm (h : Feasible m A G V ρ L) : V.IsSymm := by
  have he := (show (V.map Complex.ofReal).PosSemidef from h.gram.submatrix Sum.inl).isHermitian.eq
  ext i j
  have hh := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => (M i j).re) he
  simpa using hh

#print axioms Feasible.symm
end Phase.UnitaryMemory
