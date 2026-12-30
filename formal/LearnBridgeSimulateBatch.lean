import LearnBridgeLineChoices

/-!
# Replacing trials by private mixtures with the same laws on selected models
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Info
open ProductTest Samples

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {x : J → X} {y : J → Y} {S : Menu X} {T : Menu Y} {r N k : ℕ}
    {f : I → O → ℝ} {K : X → I → ℝ}

theorem Policy.finiteChoice (w : Law U) {Q : U → X → I → ℝ}
    (h : ∀ u, Policy S f r N (Q u)) :
    Policy S f r N (fun z i => w.avg fun u => Q u z i) := by
  let e := (Fintype.equivFin U).symm
  let W : Law (Fin (Fintype.card U)) := ⟨fun u => w.p (e u),fun u => w.pos _,
    (e.sum_comp w.p).trans w.total⟩
  have he (z i) : w.avg (fun u => Q u z i) = W.avg (fun u => Q (e u) z i) :=
    (e.sum_comp (fun u => w.p u * Q u z i)).symm
  simp_rw [he]
  exact Policy.random W (Q := fun u => Q (e u)) fun u => h _

def Simulates (S : Menu X) (T : Menu Y) (x : J → X) (y : J → Y) : Prop :=
  ∀ (W : Type) [Fintype W] (L : X → Law W), S _ L →
    ∃ (V : Type) (_ : Fintype V) (w : Law V) (Q : V → Y → Law W),
      (∀ v, T _ (Q v)) ∧ ∀ j a, (L (x j)).p a = w.avg fun v => (Q v (y j)).p a

omit [Fintype J] in
theorem Simulates.batch (h : Simulates S T x y) (D : Batch S k) :
    ∃ (V : Type) (_ : Fintype V) (w : Law V)
      (Q : V → ∀ i, Y → Law (D.Ω i)),
      (∀ v i, T _ (Q v i)) ∧ ∀ j (a : D.Record),
        (D.run (x j)).p a = w.avg fun v => ∏ i, (Q v i (y j)).p (a i) := by
  choose V g w Q hQ he using fun i => h (D.Ω i) (D.law i) (D.allowed i)
  let : ∀ i, Fintype (V i) := g
  refine ⟨(∀ i, V i),inferInstance,independent w,(fun v i => Q i (v i)),
    fun v i => hQ i _,fun j a => ?_⟩
  exact (prod_congr rfl fun i _ => he i j (a i)).trans
    (independent_mul w (fun i v => (Q i v (y j)).p (a i))).symm

#print axioms Policy.finiteChoice
#print axioms Simulates.batch

end Info
end QuantumLearning.Stationary
