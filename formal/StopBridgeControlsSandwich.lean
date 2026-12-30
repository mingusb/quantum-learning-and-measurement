import StopBridgeControlsGuarantees
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
theorem sandwich {R : Set ℝ} (hd : Loss d) (hc : Circular d) (ht : Continuous d)
    (hB : Positive B) (lower : ∀ b ∈ R, Guarantees d flex B b)
    (upper : finiteSet d flex B ⊆ R) :
    sInf R = minimax d flex B := by
  obtain ⟨b,hb⟩ := nonempty hd hB flex
  have hm : R.Nonempty := ⟨b,upper hb⟩
  have hi : BddBelow R :=
    ⟨_,fun r hr => (lower r hr).lower hd ht (Cap.total _)⟩
  refine le_antisymm ?_ (le_csInf hm fun r hr => (lower r hr).le hd ht)
  refine le_csInf (s := {r | Guarantees d flex B r}) ⟨b,finite_guarantee hb⟩ ?_
  intro r hr
  exact le_of_forall_pos_le_add (fun _ he => csInf_le hi (upper (approximate hd hc ht hr he)))

theorem finite_eq (hd : Loss d) (hc : Circular d) (ht : Continuous d)
    (hB : Positive B) :
    sInf (finiteSet d flex B) = minimax d flex B :=
  sandwich hd hc ht hB (fun _ h => finite_guarantee h) (Set.Subset.refl _)

theorem general_price (R : (ℝ → ℝ) → Bool → Multiset ℕ → Set ℝ)
    (hd : Loss d) (hc : Circular d) (ht : Continuous d)
    (lower : ∀ flex B b, b ∈ R d flex B → Guarantees d flex B b)
    (upper : ∀ flex B, finiteSet d flex B ⊆ R d flex B) :
    Tendsto (fun m => sInf (R d false (stock m)) / sInf (R d true (stock m)) / Real.log m)
      atTop (𝓝 (1/4)) := by
  have he (m : ℕ) (flex : Bool) : sInf (R d flex (stock m)) = minimax d flex (stock m) :=
    sandwich hd hc ht (legal_stock m).1 (lower _ _) (upper _ _)
  simp_rw [he]
  exact stock_gain hd ht

#print axioms sandwich
#print axioms finite_eq
#print axioms general_price
end Controls
end QuantumLearning.StopBridge.Circle
