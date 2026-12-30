import ResetBridgeOutputSlots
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

def Test (m : ℕ) (A : Axis p → Mat n) (N : Matrix (b × e) a ℂ)
    (D : Fin p → Operation a b) (Φ : Operation n a) (Y : Images p a (b × e)) :=
  Φ 1 = 1 ∧ (choi Φ).PosSemidef ∧ Y none = N ∧
  (∀ i x y, D i (Matrix.single x y (1:ℂ)) =
    (m:ℂ) • omitEnv (Y (some i) * Matrix.single x y (1:ℂ) * Nᴴ +
      N * Matrix.single x y (1:ℂ) * (Y (some i))ᴴ)) ∧
  (Matrix.fromBlocks (pullGram Φ A) (bundle Y)ᴴ (bundle Y) 1).PosSemidef

omit [Fintype b] in
theorem test_iff_program : Test m A N D Φ Y ↔ Program m A N D Φ Y := by
  have he (i : Fin p) : D i = changeMap m (Y (some i)) N ↔
      ∀ x y, D i (Matrix.single x y (1:ℂ)) =
        (m:ℂ) • omitEnv (Y (some i) * Matrix.single x y (1:ℂ) * Nᴴ +
          N * Matrix.single x y (1:ℂ) * (Y (some i))ᴴ) := by
    rw [check_units]
    simp only [changeMap,LinearMap.smul_apply,LinearMap.add_apply,cross_apply,map_add]
  constructor
  · rintro ⟨hu,hp,hn,hd,hg⟩
    exact ⟨⟨hu,hp⟩,hn,fun i => (he i).mpr (hd i),hg⟩
  intro h
  exact ⟨h.ucp.unit,h.ucp.positive,h.nominal,fun i => (he i).mp (h.changes i),h.gram⟩

omit [DecidableEq n] [DecidableEq a] [DecidableEq b] [DecidableEq e] in
theorem test_sizes (a b n e : Type) [Fintype a] [Fintype b] [Fintype n] [Fintype e] (p : ℕ) :
    Fintype.card (n × a) = Fintype.card n * Fintype.card a ∧
    Fintype.card (Axis p × a ⊕ b × e) =
      (p+1) * Fintype.card a + Fintype.card b * Fintype.card e := by
  simp [Axis,Fintype.card_option]

omit [DecidableEq e] in
theorem joint_realizes :
    Joint m f (Operations.cross N N) D ↔ Realizes m f N D := by
  rw [joint_iff]
  constructor
  · rintro ⟨ι,_,K,hk,ho,hd⟩
    exact ⟨ι,inferInstance,K,hk,ho,hd⟩
  rintro ⟨ι,_,K,hk⟩
  exact ⟨ι,inferInstance,K,hk.test,hk.nominal,hk.changes⟩

theorem gram [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    (hn : Nᴴ*N = 1) (ht : Minimal N) :
    Joint m f (Operations.cross N N) D ↔ ∃ Φ Y, Test m A N D Φ Y := by
  simp only [joint_realizes,operation_iff hf hm hn ht,test_iff_program]
  rfl

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.test_iff_program
#print axioms QuantumLearning.Reset.Output.test_sizes
#print axioms QuantumLearning.Reset.Output.joint_realizes
#print axioms QuantumLearning.Reset.Output.gram
