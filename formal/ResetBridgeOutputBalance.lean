import ResetBridgeOutputExpansion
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

omit [DecidableEq b] in
theorem product_balance (hr : Runs n b budget R)
    (Z : Fin m → ι → Mat n) (hz : ∀ j, ∑ i, (Z j i)ᴴ * Z j i = 1) :
    (∑ s : Fin m → ι, ∑ x, (R (fun j => Z j (s j)) x)ᴴ * R (fun j => Z j (s j)) x) = 1 := by
  induction hr with
  | @finish a ω _ _ _ L hL =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => ι)).sum_comp,Fintype.sum_prod_type]
    simpa only [Fin.consEquiv_apply,Fintype.sum_unique,last,Fin.cons_zero,one_smul] using
      hL (Z 0) 1 (by rw [one_smul,hz])
  | @step a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ι)).sum_comp,Fintype.sum_prod_type]
    have ht := hL (Z 0) 1 (by rw [one_smul,hz])
    rw [one_smul] at ht
    refine Eq.trans ?_ ht
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply,prepend,Fin.cons_zero,Fin.cons_succ,Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he := sum_through (L x (Z 0 i))
      (fun p : (Fin m → ι) × η x => R x (fun j => Z j.succ (p.1 j)) p.2)
      (c := 1) (by
        rw [one_smul,Fintype.sum_prod_type]
        exact ih x (Fin.tail Z) (fun j => hz j.succ))
    rwa [one_smul,Fintype.sum_prod_type] at he

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.product_balance
