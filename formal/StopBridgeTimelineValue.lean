import StopBridgeTimelineReward
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
def opportunities (a : ℕ → Gate E) (k n : ℕ) (v : E) (D : Finset ℕ) (R : ℕ → ℝ) :=
  payoff a k n v D R '' {q | Weights D q}

theorem greatest (a : ℕ → Gate E) (k : ℕ) (v : E) (hn : d.last ≤ n)
    (C : ℕ → Layout E) :
    IsGreatest (opportunities a k n v d.set (fun i => (C i).value v))
      ((Layout.node (block a k d) (fun i => C (d.atIndex i))).value v) := by
  constructor
  · let p := Layout.choice (block a k d) (fun i => C (d.atIndex i)) v
    have he (i : Fin d.count) : p i = d.unload p (d.atIndex i) := (d.inverse p i).symm
    exact ⟨_,d.unload_law (Layout.chosen (block a k d) (fun i => C (d.atIndex i)) v),
      ((Layout.bellman (block a k d) (fun i => C (d.atIndex i)) v).trans
        (evaluate he hn C)).symm⟩
  rintro _ ⟨q,hq,rfl⟩
  have he (i : Fin d.count) : d.load q i = q (d.atIndex i) := by
    rw [Choices.load,Choices.point_at]
  exact (evaluate he hn C).symm.trans_le
    (Layout.upper (block a k d) (fun i => C (d.atIndex i)) v (d.load_law hq))

theorem install_value (a : ℕ → Gate E) (k : ℕ) (v : E) (hn : d.last ≤ n)
    (c : ℕ → Tree) :
    IsGreatest (opportunities a k n v d.set (fun i => (install a (c i) (k+i)).value v))
      ((install a (.node d c) k).value v) :=
  greatest a k v hn fun i => install a (c i) (k+i)

theorem eq_of_agree {R R' : ℕ → ℝ} (h : ∀ i ∈ D, R i = R' i) :
    opportunities a k n v D R = opportunities a k n v D R' := by
  have he : payoff a k n v D R = payoff a k n v D R' := by
    funext q
    exact congrArg (_+·) (sum_congr rfl fun i hi => congrArg (q i * ·) (h i hi))
  rw [opportunities,opportunities,he]

#print axioms greatest
#print axioms install_value
#print axioms eq_of_agree
end QuantumLearning.StopBridge.Timeline
