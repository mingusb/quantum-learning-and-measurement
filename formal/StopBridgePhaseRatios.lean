import StopBridgePhaseLaboratory
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Prices.Labs

open MeasurablePolicy
variable {m n : ℕ} {t : Tree} {B : Multiset ℕ} {F : Set (List ℕ)}
def gain (F : Set (List ℕ)) := sSup (continuing F) / sSup (predeclared F)
def permutations (B : Multiset ℕ) := {l : List ℕ | (l : Multiset ℕ) = B}

theorem gain_tree (t : Tree) : gain t.allowed = t.ratio := by
  rw [gain,(stopped t).csSup_eq,(declared t).csSup_eq]
  rfl

theorem stock_eq (h : Stock B t) : permutations B = t.allowed :=
  Set.ext fun l => (h l).symm

def inventory (m : ℕ) :=
  {x | ∃ B : Multiset ℕ, B.sum = m ∧ Positive B ∧ gain (permutations B) = x}

def varying (m : ℕ) :=
  {x | ∃ F : Set (List ℕ), Family m F ∧ gain F = x}

theorem fixed_ratios (m : ℕ) : inventory m = fixedRatios m := by
  ext x
  constructor
  · rintro ⟨B,hb,hp,rfl⟩
    obtain ⟨t,ht⟩ := hp.tree
    exact ⟨B,t,hb,ht,by rw [stock_eq ht,gain_tree]⟩
  rintro ⟨B,t,hb,ht,rfl⟩
  exact ⟨B,hb,ht.positive,by rw [stock_eq ht,gain_tree]⟩

theorem all_ratios (m : ℕ) : varying m = allRatios m := by
  ext x
  constructor
  · rintro ⟨F,hf,rfl⟩
    obtain ⟨t,rfl⟩ := hf.realized
    exact ⟨t,hf.total,(gain_tree t).symm⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨_,Tree.family ht,gain_tree t⟩

theorem maxima (m : ℕ) :
    IsGreatest (inventory m) (rho m) ∧ IsGreatest (varying m) (rhoAll m) := by
  rw [fixed_ratios,all_ratios]
  exact ⟨fixed_max m,all_max m⟩

#print axioms gain_tree
#print axioms fixed_ratios
#print axioms all_ratios
#print axioms maxima
end QuantumLearning.StopBridge.Prices.Labs
