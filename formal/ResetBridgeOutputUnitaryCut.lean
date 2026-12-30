import ResetBridgeOutputRobust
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

theorem nominal [Nonempty a] (hf : f 0 = 1) {D : Fin p → Operation a a}
    (hs : Physical cap m f LinearMap.id D) :
    Enough (Fintype.card a) m cap := by
  obtain ⟨ω,_,R,hr,hl⟩ := hs.finite
  have hh := hl.1
  rw [hf,repeatOutput,← picture_apply] at hh
  have he := picture_injective hh
  have ho : output (R (fun _ => 1)) = outer (1:Mat a) 1 :=
    pure_output (fun X => by
      rw [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
      exact LinearMap.congr_fun he X)
  obtain ⟨⟨x,hx⟩,hw⟩ := nominal_cut (by simp) ho
  intro j hj
  obtain ⟨d,_,hd,C,L,_,hh',_⟩ := hr.through (fun _ : Unit => 1) ⟨j,by omega⟩ hj x
  exact (hw x hx d C L hh').trans hd

variable {H : Fin p → Mat n} {G : Fin p → Mat a}
theorem unitary_cut [Nonempty a] (hf : Sensor f (tangent H)) (hm : 0 < m)
    (hh : ∀ i, (H i).IsHermitian) (hg : ∀ i, (G i).IsHermitian) :
    Physical cap m f LinearMap.id (shifts G) ↔
      Transforms m H G ∧ Enough (Fintype.card a) m cap := by
  constructor
  · intro hp
    exact ⟨(unitary_joint hf hm hh hg).mp hp.joint,nominal hf.nominal hp⟩
  rintro ⟨ht,hb⟩
  exact physical_iff.mpr (((unitary_design hf hm hh hg le_rfl).mpr ht).layout hb)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.nominal
#print axioms QuantumLearning.Reset.Output.unitary_cut
