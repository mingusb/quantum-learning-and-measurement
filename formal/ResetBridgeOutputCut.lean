import ResetBridgeOutputLayout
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

omit [DecidableEq b] [Fintype ι] in
theorem Layout.through (hl : Layout n b cap R) (Z : ι → Mat n) (j : Fin m)
    (hj : j.val+1 < m) (x : ω) :
    ∃ (d : Type) (_ : Fintype d), Fintype.card d ≤ cap j.val ∧
      Fits d (R (fun _ => 1) x) (fun i => R (place j (Z i)) x) := by
  induction hl with
  | finish _ => omega
  | @step cap a d ω _ _ _ _ _ η _ m L R hd hL hR ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [prepend,place_tail,place_head]
      exact ⟨d,_,hd,R x.1 (fun _ => 1) x.2,L x.1 1,fun i => L x.1 (Z i),rfl,fun _ => rfl⟩
    | succ j =>
      obtain ⟨d',_,hb,hf⟩ := ih x.1 j (Nat.lt_of_succ_lt_succ hj) x.2
      simp only [prepend,place_succ_tail,place_succ_head]
      exact ⟨d',_,hb,hf.input (L x.1 1)⟩

omit [DecidableEq b] [Fintype ι] in
theorem Layout.required (hl : Layout n b cap R) {H : ι → Mat n} {z : ℕ}
    (he : Probes.Retains R H z) : Enough z m cap := by
  obtain ⟨⟨x,hx⟩,ht⟩ := he
  intro j hj
  let i : Fin m := ⟨j,by omega⟩
  obtain ⟨d,_,hd,hf⟩ := hl.through (fun t => kick (H t)) i hj x
  exact (ht x hx i hj d hf).trans hd

def ceiling (m : ℕ) (cap : ℕ → ℕ) := ∑ j ∈ Finset.range m, cap j

theorem bounded (cap : ℕ → ℕ) (m : ℕ) : Bounded (ceiling m cap) m cap :=
  fun _ hj => Finset.single_le_sum (f := cap) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Layout.through
#print axioms QuantumLearning.Reset.Output.Layout.required
#print axioms QuantumLearning.Reset.Output.bounded
