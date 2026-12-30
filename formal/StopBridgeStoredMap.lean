import StopBridgeCoherent
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {r p h m : ℕ} {n q : Type} [Fintype n] [DecidableEq n]
  [Fintype q] [DecidableEq q] {W : Matrix (n × q) (Direction r) ℂ}
  {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}

def emptyWire (n : Type) (r : ℕ) : Matrix (Direction r) (Slots 0 n) ℂ :=
  Matrix.of fun i _ => (basis none i : ℂ)

theorem empty_normal (n : Type) [Fintype n] [DecidableEq n] (r : ℕ) :
    NormalFamily (fun _ : Unit => emptyWire n r) := by
  intro C _
  simp [emptyWire,basis,Matrix.trace,Matrix.mul_apply,tensor]

omit [DecidableEq n] in
theorem empty_state (r : ℕ) (U : Mat n) :
    emptyWire n r *ᵥ productKet 0 U = (fun i => (basis none i : ℂ)) := by
  funext i
  simp [emptyWire,Matrix.mulVec,dotProduct,productKet]

theorem column_iso {E F H : Type} [Fintype E] [Fintype F] [Fintype H]
    [DecidableEq H] [DecidableEq E] {U : Matrix F H ℂ} {V : Matrix H E ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,hu,Matrix.mul_one,hv]

def encode (U : Mat n) (W : Matrix (n × q) (Direction r) ℂ) :=
  (Uᴴ ⊗ₖ (1 : Mat q)) * W

def outgoing (U X : Mat n) (W : Matrix (n × q) (Direction r) ℂ) :=
  (X ⊗ₖ (1 : Mat q)) * encode U W

omit [DecidableEq n] in
theorem inside (U X : Mat n) (W : Matrix (n × q) (Direction r) ℂ) :
    Wᴴ * outgoing U X W = gate W U X := by
  rw [outgoing,encode,← Matrix.mul_assoc (X ⊗ₖ _),← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rfl

theorem repeated_transfer (hu : Sensor f A) (hw : Wᴴ * W = 1) (m : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (D : H → Matrix (Direction r) (Slots m n) ℂ),
      NormalFamily D ∧ ∀ θ,
      Senses (controlledGate W f) θ m (fun h => D h *ᵥ productKet m (f θ)) := by
  have he : (encode (f 0) W)ᴴ * encode (f 0) W = 1 :=
    column_iso (inverse_tensor_isometry (hu.unitary 0)) hw
  induction m with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => emptyWire n r,empty_normal _ _,fun θ => ?_⟩
    simp only [empty_state]
    exact Senses.start _ _
  | succ m ih =>
    obtain ⟨H,hH,D,hn,hd⟩ := ih
    have hm := ((hn.through _ (fun _ => he)).query).split _
      (fun _ => rebound_complete none hw)
    refine ⟨_,_,_,hm,fun θ => ?_⟩
    have hf : (f θ ⊗ₖ (1 : Mat q))ᴴ * (f θ ⊗ₖ (1 : Mat q)) = 1 := by
      rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
        hu.unitary,Matrix.one_mul,Matrix.one_kronecker_one]
    intro T R y
    have hs := Senses.step (hd θ) hw (column_iso hf he) (inside (f 0) (f θ) W) R y
    simp only [← Matrix.mulVec_mulVec, pureWire_product]
    simpa only [← Matrix.mulVec_mulVec] using hs

#print axioms empty_normal
#print axioms repeated_transfer
end Phase.UnitaryMemory
