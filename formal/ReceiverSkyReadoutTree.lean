import ReceiverSkyErrorSaving

/-!
# Finite records of actual phase experiments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open QuantumLearning.Receiver

/-- A pure input including the fresh reference splits into x and y on the two
eigenspaces of the gate. Each linear outcome map may include a dilation and a
discarded register. Only the outcome is carried forward to the next node. -/
inductive readoutTree : ℕ → (ℂ → ℝ) → Prop
  | decide (c : ℝ) (lo : 0 ≤ c) (hi : c ≤ 1) : readoutTree 0 (fun _ => c)
  | call {n m : ℕ}
      {D H : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x y : D) (L : Fin m → D →ₗ[ℂ] H) (g : Fin m → ℂ → ℝ)
      (total : ∀ z : ℂ, ‖z‖ = 1 → ∑ i, ‖L i (x + z • y)‖^2 = 1)
      (sub : ∀ i, readoutTree n (g i)) :
      readoutTree (n+1) (fun z => ∑ i, ‖L i (x + z • y)‖^2*g i z)

theorem extend_tree {n : ℕ} {P : ℂ → ℝ} (h : readoutTree n P) :
    ∃ Q, classicalRecord n Q ∧ ∀ z : ℂ, ‖z‖ = 1 → Q z = P z := by
  induction h with
  | decide c lo hi => exact ⟨_,.guess c lo hi,fun _ _ => rfl⟩
  | call x y L g total _ ih =>
    choose f hf he using fun i => fresh_outcome (L i x) (L i y)
    choose q hq eq using ih
    have hx (z : ℂ) (hz : ‖z‖ = 1) (i) : f i z = ‖L i (x + z • y)‖^2 := by
      rw [he i z hz,map_add,map_smul]
    have hs (z : ℂ) (hz : ‖z‖ = 1) : ∑ i, f i z = 1 := by
      simp only [hx z hz]
      exact total z hz
    refine ⟨_,.observe f q hf hs hq,?_⟩
    intro z hz
    apply Finset.sum_congr rfl
    intro i _
    rw [hx z hz i,eq i z hz]

theorem adaptive_readout_bound {P : ℂ → ℝ} {p : ℝ} (h : readoutTree 3 P)
    (hp : separatesArcs splitFactor P p) :
    p ≤ 1/2+Real.sqrt 14/8 ∧ 1-arcValue splitFactor < (1-0.325)*(1-p) := by
  obtain ⟨Q,ht,he⟩ := extend_tree h
  have hv : separatesArcs splitFactor Q p := by
    intro z w hz hw ha hb
    rw [he z hz,he w hw]
    exact hp z w hz hw ha hb
  exact ⟨written_ceiling ht hv,memory_saves _ _ ht hv⟩

theorem printed_error_percent :
    2.177468 < 100*(1-arcValue splitFactor) ∧
    100*(1-arcValue splitFactor) < 2.177469 := by
  constructor <;> linarith only [quarter_probabilities.2.2.1,quarter_probabilities.2.2.2]

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.extend_tree
#print axioms QuantumLearning.Receiver.Decision.Sky.adaptive_readout_bound
#print axioms QuantumLearning.Receiver.Decision.Sky.printed_error_percent
