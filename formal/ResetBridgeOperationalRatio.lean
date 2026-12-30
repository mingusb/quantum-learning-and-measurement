import ResetBridgePerformance

/-!
# Supremal ratio on actual gates, including fully permutable repeated phases
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Filter Topology ResetInventory Endpoint
namespace Setup

variable {m : ℕ} {z : ℝ}


def ratios (allowed : Setup → Prop) (r q a b : Bool) (m : ℕ) : Set ℝ :=
  {x | ∃ S : Setup, allowed S ∧ Tree.exactCalls m S.tree ∧ 0 < S.performance q b true ∧
    x = S.performance r a false / S.performance q b true}

def tested (allowed : Setup → Prop) (m : ℕ) (t : Tree) :=
  Tree.exactCalls m t ∧ ∃ S : Setup, allowed S ∧ S.tree = t

lemma ratios_eq (allowed : Setup → Prop) (r q a b : Bool) (m : ℕ) :
    ratios allowed r q a b m = Tree.ratios (tested allowed) a b m := by
  ext x
  simp only [ratios,Tree.ratios,tested,Set.mem_ofPred_eq,performance_eq]
  constructor
  · rintro ⟨S,hS,hc,hp,he⟩
    exact ⟨S.tree,⟨hc,S,hS,rfl⟩,hp,he⟩
  · rintro ⟨_,⟨hc,S,hS,rfl⟩,hp,he⟩
    exact ⟨S,hS,hc,hp,he⟩

theorem ratio_family {allowed : Setup → Prop}
    (h : ∀ z : ℝ, 0 < z → ∀ᶠ m in atTop, allowed (repeated z m)) (r q a b : Bool) :
    Tendsto (fun m : ℕ => sSup (ratios allowed r q a b m)/Real.sqrt (Real.log m))
      atTop (𝓝 (1/2)) := by
  simp only [ratios_eq]
  refine Tree.ratio_tends a b (Eventually.of_forall fun _ _ ht => ht.1.budget_eq.le) ?_
  intro z hz
  filter_upwards [h z hz,Tree.experiment_exact z] with m hm he
  exact ⟨he,repeated z m,hm,repeated_tree z m⟩

def permutable (S : Setup) :=
  ∃ γ l, S.Repeated γ ∧ ∀ x, x ∈ S.tree.durations ↔ x.Perm l

theorem supremal_ratio (r q a b : Bool) :
    Tendsto (fun m : ℕ => sSup (ratios (fun _ => True) r q a b m)/Real.sqrt (Real.log m))
      atTop (𝓝 (1/2)) ∧
    Tendsto (fun m : ℕ => sSup (ratios permutable r q a b m)/Real.sqrt (Real.log m))
      atTop (𝓝 (1/2)) :=
  ⟨ratio_family (fun _ _ => Eventually.of_forall fun _ => trivial) r q a b,
    ratio_family (fun z _ => Eventually.of_forall fun m =>
      ⟨_,_,repeated_gates z m,repeated_permutations z m⟩) r q a b⟩

end Setup
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Setup.ratio_family
#print axioms QuantumLearning.GatePair.Setup.supremal_ratio
