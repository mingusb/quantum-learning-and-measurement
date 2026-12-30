import ResetBridgeOutputLoss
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
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable {S : Schedule n a (a × n × n) m}

variable {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}
variable [Nonempty a] {Z : ι → Mat n}

set_option maxHeartbeats 500000 in
omit [DecidableEq b] in
theorem Layout.error (hr : Layout n b cap R) (hq : Score.Reference (Probes.normalize P) (Probes.normalize ∘ W))
    (Z : ι → Mat n) (j : Fin m) (hj : j.val + 1 < m) :
    Score.mass (Probes.normalize P) (Probes.normalize ∘ R (fun _ => 1)) * deficit P W (cap j.val) ≤
      1 - Score.mass (Probes.normalize P) (Probes.normalize ∘ R (fun _ => 1)) +
        Score.loss (Probes.normalize P) (Probes.normalize ∘ W) (Probes.normalize ∘ R (fun _ => 1))
          (fun i h => Probes.normalize (R (place j (Z i)) h)) := by
  let B := R (fun _ => 1)
  let Y := fun i => R (place j (Z i))
  have hk (h : ω) : (EchoMemory.pack (B h) (fun i => Y i h)).rank ≤ cap j.val := by
    obtain ⟨d,_,hd,hf⟩ := hr.through Z j hj h
    exact hf.rank.trans hd
  rw [← Score.mass_complement hq.unit (show ∑ h, ‖(Probes.normalize ∘ B) h‖ ^ 2 = 1 from
    normalized_paths (hr.runs (bounded _ _))),Score.loss,Finset.sum_comm,
    ← Finset.sum_add_distrib,Score.mass,Finset.sum_mul]
  exact sum_le_sum (fun h _ => cut_error P (B h) W (fun i => Y i h) _ (hk h))

omit [DecidableEq b] in
theorem Layout.cut_bound [DecidableEq ι] (hr : Layout n b cap R)
    (hq : Quality P W G)
    (hz : ∑ i, (Z i)ᴴ * Z i = (Fintype.card ι : ℂ) • (1 : Mat n)) (k : Fin m)
    (hk : k.val + 1 < m) :
    statistic P W (fun i => ∑ j, outputD (R (fun _ => 1)) (R (place j (Z i)))) ≤
      margin m (Fintype.card ι) (evaluation P P (output (R (fun _ => 1))))
        (deficit P W (cap k.val)) := by
  rw [statistic_sum P W _ (fun j i => R (place j (Z i))),eval_nominal]
  have hR := hr.runs (bounded _ _)
  exact Single.bound hq.normalized (normalized_paths hR)
    (normalized_queries hR hz) k (hr.error hq.normalized Z k hk)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.Layout.error
#print axioms QuantumLearning.Reset.Output.Layout.cut_bound
