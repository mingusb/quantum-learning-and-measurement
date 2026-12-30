import StopBridgeAllPrice
import StopBridgeMeasuredProfile
import StopBridgeMeasuredComplete
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
noncomputable section
namespace QuantumLearning.StopBridge.Prices.Labs

open MeasurablePolicy
variable {m n : ℕ} {t : Tree} {B : Multiset ℕ} {F : Set (List ℕ)}
def segments (i : ℕ) : Segment ℝ :=
  ⟨max 1 i, by omega, fun _ => Menu.single Repeat.gate⟩

theorem finite_menu (i : ℕ) : Schedules.Settings.FiniteMenu (segments i) :=
  fun _ _ => Set.finite_singleton _

theorem segment_price (h : 0 < n) :
    Declared.price segments 1 n = (n:ℝ)^2 := by
  simp [Declared.price,Segment.width,segments,Menu.single_width,Repeat.width,max_eq_right (show 1 ≤ n from h)]

theorem cost_list {l : List ℕ} (hl : l ∈ t.allowed) :
    Declared.cost (Declared.price segments 1) l = Tree.cost l := by
  apply congrArg List.sum
  exact List.map_congr_left fun i hi => segment_price (Tree.positive hl i hi)

def paths (t : Tree) : Declared.Schedules ℕ :=
  ⟨t.allowed,t.finite,t.active⟩

theorem paths_value (t : Tree) : (paths t).value segments 1 = t.declared := by
  apply le_antisymm
  · rw [Declared.Schedules.value,cost_list (t:=t) ((paths t).best_mem segments 1)]
    exact t.declared_max.2 ⟨_,(paths t).best_mem segments 1,rfl⟩
  obtain ⟨l,hl,he⟩ := t.declared_max.1
  rw [← he,← cost_list hl]
  exact (paths t).dominates segments 1 l hl

def predeclared (F : Set (List ℕ)) :=
  {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
    Schedules.Realizable (Declared.Flexible segments) F P ∧
      StopFilter.information (observe 1 P) = r}

def continuing (F : Set (List ℕ)) :=
  {r : ℝ | ∃ (u : Tree) (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
    u.allowed = F ∧ Extended.PhysicalLaw u.layout P ∧
      StopFilter.information (observe 1 P) = r}

theorem declared (t : Tree) : IsGreatest (predeclared t.allowed) t.declared := by
  rw [← paths_value]
  exact Schedules.Settings.maximum (paths t) (Schedules.Settings.finite_basis finite_menu) 1

theorem stopped (t : Tree) : IsGreatest (continuing t.allowed) t.stopped := by
  constructor
  · obtain ⟨Ω,hΩ,P,hp,he⟩ := (Extended.optimal t.layout 1).1
    exact ⟨t,Ω,hΩ,P,rfl,hp,he⟩
  rintro _ ⟨u,Ω,hΩ,P,hu,hp,rfl⟩
  rw [← Tree.same hu]
  exact (Extended.upper hp 1).2.2

#print axioms paths_value
#print axioms declared
#print axioms stopped
end QuantumLearning.StopBridge.Prices.Labs
