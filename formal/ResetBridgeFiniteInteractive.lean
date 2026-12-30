import ResetBridgeFiniteCollect
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.CombFactor QuantumLearning.Block.Last CalibrationDecisions

variable {p : List Port} {a : Port} {T U A B Ω : Type}
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Ω]
  {pre : Earlier T} {L : Mat T} {X Y H K : Mat (B × T × A)}
  {m k n N R : ℕ} {ε η : ℝ}
open MeasureTheory Block.Learn
variable {I M D T' P G : Type} [Fintype M] [DecidableEq M]
  [Fintype D] [DecidableEq D] [Fintype T'] [DecidableEq T'] [Nonempty T']
  [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] [Nonempty G]
  [MeasurableSpace I] {root : Stage P PUnit} {pending : Pending P M}
  {ρ : Mat (B × P) → Mat (M × D)}
  {q : Source B P → Set I → ℝ} {t : ℕ}

omit [Nonempty T] [Nonempty A] [Nonempty B] in
lemma chance_cons (L : Readout (B × T × A) t Ω) (X : Mat (B × T × A))
    (U : (Fin (n+1) → Ω) → Prop) :
    Block.Learn.chance (L.law X) U = ∑ y, L.prob (normalized X) y *
      Block.Learn.chance (L.law X) (fun w : Fin n → Ω => U (Fin.cons y w)) := by
  classical
  unfold Block.Learn.chance
  rw [Finset.sum_filter,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (if U (Fin.cons y w) then L.law X (Fin.cons y w : Fin (n+1) → Ω) else 0) = _
  rw [mul_ite,mul_zero]
  simp only [Readout.law,iid,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem fixed_tree (L : Readout (B × T × A) t Ω) (pre : Earlier T)
    (ht : t ≤ R) (f : (Fin n → Ω) → I) :
    Interactive (pre.start A) R (n*t)
      (fun X s => Block.Learn.chance (L.law X.val) (fun w => f w ∈ s)) := by
  induction n with
  | zero =>
    classical
    refine ⟨PUnit, inferInstance, inferInstance, bell PUnit, bell_positive _, bell_trace _, ?_⟩
    have h : Interaction (B := B) (pre.start A) R .empty 0 (0*t)
        (fun _ => bell PUnit) (fun _ s =>
          s.indicator (fun _ => (Matrix.trace (bell PUnit)).re) (f default)) :=
      .emit (f default)
    simpa only [Block.Learn.chance,Finset.sum_filter,Fintype.sum_unique,Readout.law,iid,
      Finset.prod_of_isEmpty,Set.indicator,bell_trace,Complex.one_re] using h
  | succ n ih =>
    rw [Nat.succ_mul]
    simp_rw [chance_cons]
    exact gather L pre ht _ (fun y => ih (fun w => f (Fin.cons y w)))

end QuantumLearning.Reset.FinitePorts

#print axioms QuantumLearning.Reset.FinitePorts.chance_cons
#print axioms QuantumLearning.Reset.FinitePorts.fixed_tree
