import WordSelectionRatio

/-!
# Linear scores for the individual devices
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

variable {ι Ω : Type} {B : ι → Type} {slots : Ω → Finset ι} {α : ℝ}

structure Scheduler (slots : Ω → Finset ι) (α : ℝ) where
  pick : (ι → ℝ) → Ω
  range : α ∈ Icc (0:ℝ) 1
  works (z : ι → ℝ) : (∀ i, 0 ≤ z i) →
    ∀ w : Ω, α * ∑ i ∈ slots w, z i ≤ ∑ i ∈ slots (pick z), z i

structure Menu (B : ι → Type) where
  K : ∀ i, Set (B i)
  x : ∀ i, B i → ℝ
  c : ∀ i, B i → ℝ
  bounds : ∀ i, ∀ b ∈ K i, c i b ∈ Icc (0:ℝ) 6
  idle : ∀ i, ∃ b ∈ K i, x i b = 0 ∧ c i b = 0

variable (L : Menu B)

def Menu.value (q : ℝ) (i : ι) (b : B i) := L.x i b - q * L.c i b

structure Local (M : Menu B) where
  find : ℝ → ∀ i, B i
  mem : ∀ q i, find q i ∈ M.K i
  best : ∀ q i, ∀ b ∈ M.K i, M.value q i b ≤ M.value q i (find q i)

theorem Menu.attain [∀ i, TopologicalSpace (B i)] (hc : ∀ i, IsCompact (L.K i))
    (hx : ∀ i, Continuous (L.x i)) (hy : ∀ i, Continuous (L.c i)) : Nonempty (Local L) := by
  have h : ∀ q i, ∃ b ∈ L.K i, IsMaxOn (L.value q i) (L.K i) b := by
    intro q i
    obtain ⟨a,ha,_⟩ := L.idle i
    exact (hc i).exists_isMaxOn ⟨a,ha⟩ ((hx i).sub ((hy i).const_mul q)).continuousOn
  choose f hm ho using h
  exact ⟨⟨f,hm,fun q i _ hb => ho q i hb⟩⟩

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.Menu.attain

