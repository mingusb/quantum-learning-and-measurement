import LearnBridgeExpectation

/-!
# Finite quadrature of the directional measurement

Arbitrary prescribed continuous scalar functions of the report are
preserved on every state by a fixed finite POVM. In particular the
laboratory can require exact means along a net and the test moments.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  {t i : ℕ} {ι : Type*} [Fintype ι]

structure DirectionPiece (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) where
  n : ℕ
  U : Fin n → CircleGrid D i
  E : Fin n → Mat (Fin t → D)
  pos : ∀ y, 0 ≤ E y
  total : ∑ y, E y = shell D t i

def DirectionPiece.keeps (P : DirectionPiece D t i) (f : Mat D → ℝ) :=
  ∑ y, f (angularReport t i (P.U y)) • P.E y =
    ∫ u, f (angularReport t i u) • directionDensity t i u ∂surface D i

theorem finite_piece (t i : ℕ) (f : ι → Mat D → ℝ) (hf : ∀ j, Continuous (f j)) :
    ∃ P : DirectionPiece D t i, ∀ j, P.keeps (f j) := by
  let F : Option ι → CircleGrid D i → Mat (Fin t → D)
    | none => directionDensity t i
    | some j => fun u => f j (angularReport t i u) • directionDensity t i u
  have h : ∀ j, Integrable (F j) (surface D i) := by
    rintro (_ | j)
    · exact compact_int (directionDensity_continuous D t i)
    · exact compact_int (((hf j).comp (angularReport_continuous D t i)).smul
        (directionDensity_continuous D t i))
  obtain ⟨n, U, w, hw, he⟩ := joint_quadrature F h
  let P : DirectionPiece D t i :=
    { n := n, U := U, E := fun y => w y • directionDensity t i (U y)
      pos := fun y => smul_nonneg (hw y) (directionDensity_nonneg _ _ _)
      total := (he none).trans (directions_total D t i) }
  refine ⟨P, ?_⟩
  intro j
  exact Eq.trans (sum_congr rfl fun y _ => smul_comm _ _ _) (he (some j))

theorem DirectionPiece.eval (P : DirectionPiece D t i) {f : Mat D → ℝ}
    (hp : P.keeps f) (hf : Continuous f) (ρ : Mat D) :
    ∑ y, f (angularReport t i (P.U y)) * mass (P.E y) (copies t ρ) =
      ∫ u, angularWeight t i ρ u • f (angularReport t i u) ∂surface D i := by
  have h : Continuous (fun u => f (angularReport t i u) • directionDensity t i u) :=
    (hf.comp (angularReport_continuous D t i)).smul (directionDensity_continuous D t i)
  simp_rw [← mass_smul]
  rw [← mass_sum, hp, ← mass_integral (compact_int h)]
  exact integral_congr_ae (ae_of_all _ fun u => by
    dsimp only
    rw [mass_smul, smul_eq_mul, mul_comm]
    rfl)

variable {Ω : Type} [Fintype Ω]

def Readout.Directional (R : Readout D t Ω) :=
  ∀ y, ∃ (i : Fin t) (u : CircleGrid D i), R.report y = angularReport t i u

def Readout.matches (R : Readout D t Ω) (f : Mat D → ℝ) :=
  ∀ ρ, Mixed ρ → ∑ y, f (R.report y) * R.prob ρ y = ∫ H, f H ∂reportLaw t ρ

theorem exact_readout (ht : 0 < t) (f : ι → Mat D → ℝ) (hf : ∀ j, Continuous (f j)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (R : Readout D t Ω),
      R.Directional ∧ ∀ j, R.matches (f j) := by
  choose A hA using fun i => finite_piece t i f hf
  let Y := Σ i : Fin t, Fin (A i.val).n
  let R : Readout D t Y :=
    { effect := fun y => (A y.1.val).E y.2
      report := fun y => angularReport t y.1.val ((A y.1.val).U y.2)
      positive := fun y => (A y.1.val).pos y.2
      total := by
        rw [Fintype.sum_sigma]
        simp_rw [DirectionPiece.total]
        rw [Fin.sum_univ_eq_sum_range (shell D t), shell_sum D ht]
      hermitian := fun y => angularReport_self _ _ _ }
  refine ⟨Y, inferInstance, R, fun y => ⟨y.1, (A y.1.val).U y.2, rfl⟩, ?_⟩
  intro j ρ hρ
  rw [reportLaw_integral t hρ (hf j), Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i => ∫ u, angularWeight t i ρ u •
      f j (angularReport t i u) ∂surface D i)]
  exact sum_congr rfl fun i _ => (A i.val).eval (hA i.val j) (hf j) ρ

#print axioms finite_piece
#print axioms exact_readout

end QuantumLearning.Block.Learn
