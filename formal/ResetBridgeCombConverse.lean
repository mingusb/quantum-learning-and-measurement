import ResetBridgeCombInstrument

/-!
# Pulling the final operation back to the process matrix
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}

open QuantumLearning.Block.Last

variable {n k Ω : Type} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype Ω]
  {K W : Ω → k × n → Matrix k n ℂ} {L : Mat n}
  {φ : Ω → Mat n →ₗ[ℂ] Mat k}


open Testing

variable {D : Type} [Fintype D]

def path (J : D → Matrix k n ℂ) := ∑ d, oneKraus (J d)

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
theorem path_eq (J : D → Matrix k n ℂ) (X : Mat n) : path J X = instrument J X := by
  simp only [path,LinearMap.sum_apply,oneKraus,LinearMap.coe_mk,AddHom.coe_mk,instrument]

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
theorem path_cp (J : D → Matrix k n ℂ) : CP (path J) := by
  intro R _ _ X hx
  have : amplify (path J) X = ∑ d, amplify (oneKraus (J d)) X := by
    ext i j
    simp only [amplify,path,LinearMap.sum_apply,of_apply,Matrix.sum_apply]
  rw [this]
  exact Finset.sum_nonneg (fun i _ => oneKraus_cp (J i) R X hx)

variable {G : Register}

def branch (T : Tester P G) (J : D → Matrix k G ℂ) :=
  path (fun d => J d * normalizedWires T)

omit [Fintype k] [DecidableEq k] in
theorem branch_eq (T : Tester P G) (J : D → Matrix k G ℂ) (X : Sq P ℂ) :
    branch T J X = instrument J (normalizedWires T * X * (normalizedWires T)ᴴ) := by
  rw [branch,path_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype k] [DecidableEq k] in
theorem physical_output (T : Tester P G) (J : D → Matrix k G ℂ)
    (ho : outputDim P ≠ 0) (c : Circuit P) (z : ℂ) :
    branch T J (c.scaled z) = instrument J (T.run c z * (T.run c z)ᴴ) := by
  rw [branch_eq,output_eq _ ho]

omit [DecidableEq k] in
theorem physical_rule (T : Tester P G) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    (W : Ω → k × G → Matrix k G ℂ) (hw : sumEffect W = 1) :
    Instrument (Causal P) (fun y => branch T (W y)) := by
  refine ⟨fun _ => path_cp _,fun X hx => ?_⟩
  simp only [branch_eq]
  rw [← effect_trace,hw,Matrix.one_mul,trace_mul_cycle,
    normalization,trace_mul_comm]
  exact (T.portTester ha ho).2 X hx.affine

theorem instrument_iff {φ : Ω → Sq P ℂ →ₗ[ℂ] Mat k}
    (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    Instrument (Causal P) φ ↔
    ∃ (T : Tester P (history P)) (W : Ω → k × history P → Matrix k (history P) ℂ),
      sumEffect W = 1 ∧ φ = fun y => branch T (W y) := by
  constructor
  · intro h
    obtain ⟨hΩ,hk⟩ := h.nonempty ((Causal.iff_affine ha ho).mpr (proc_one _))
    obtain ⟨F,hf,ht,hL⟩ := h.total
    obtain ⟨T,hT⟩ := filters ha ho (F:=F) ⟨hf,fun X hx =>
      by rw [trace_mul_comm,ht X ((Causal.iff_affine ha ho).mpr hx)]⟩
    obtain ⟨W,hw,hW⟩ := hL _ hT hΩ hk
    refine ⟨T,W,hw,funext fun y => LinearMap.ext fun X => ?_⟩
    rw [branch_eq,hW]
  · rintro ⟨T,W,hw,rfl⟩
    exact physical_rule T ha ho W hw

end QuantumLearning.Reset.Ports

#print axioms QuantumLearning.Reset.Ports.physical_output
#print axioms QuantumLearning.Reset.Ports.instrument_iff
