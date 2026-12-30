import StopBridgeSegment

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Segment
variable (s : Segment E)

def front (K : Set (E →L[ℝ] ℝ)) :=
  {z | ∃ (g : E →L[ℝ] ℝ), g ∈ s.rates ∧ ∃ h ∈ K, ∃ r c : ℝ,
    r^2 + c^2 ≤ 1 ∧ r • g + c • h = z}

theorem front_compact {K : Set (E →L[ℝ] ℝ)} (hk : IsCompact K) :
    IsCompact (s.front K) := by
  let f (x : (ℝ × (Unit → ℝ)) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) :=
    x.1.1 • x.2.1 + x.1.2 () • x.2.2
  have he : s.front K = f '' (budget Unit ×ˢ s.rates ×ˢ K) := by
    ext z
    constructor
    · rintro ⟨g,hg,h,hh,r,c,hc,rfl⟩
      exact ⟨((r,fun _ => c),g,h),⟨by simpa [budget] using hc,hg,hh⟩,rfl⟩
    · rintro ⟨⟨⟨r,c⟩,g,h⟩,⟨hc,hg,hh⟩,rfl⟩
      exact ⟨g,hg,h,hh,r,c (),by simpa [budget] using hc,rfl⟩
  rw [he]
  exact ((budget_compact Unit).prod (s.rates_compact.prod hk)).image (by unfold f; fun_prop)

theorem fixed_combine (a : ℕ → Gate E) (u : (s.fixed a).Controls)
    {q : ℕ → ℝ} (hq : StopTail.IsLaw 1 q) (r : ℝ) (c : Fin 1 → ℝ)
    (G : Fin 1 → E →L[ℝ] ℝ) :
    (s.fixed a).combineGain u q r c G =
      r • (∑ j ∈ range s.length, (a j).gain (u j)) + c 0 • G 0 := by
  have he : q 0 = 1 := by simpa only [sum_range_one] using hq.mass
  change r • (s.fixed a).gain u q + (∑ i : Fin 1, (√(q i) * c i) • G i) = _
  rw [s.gain_fixed a u hq]
  rw [Fin.sum_univ_one,Fin.val_zero,he,Real.sqrt_one,one_mul]

theorem front_iff {K : Set (Layout E)} {z : E →L[ℝ] ℝ} :
    z ∈ s.front {h | ∃ T ∈ K, Design T h} ↔
      ∃ a, s.Permitted a ∧ ∃ T ∈ K, Design (Layout.fixed s.length s.positive a T) z := by
  constructor
  · rintro ⟨_,⟨a,ha,u,rfl⟩,h,⟨T,ht,hd⟩,r,c,hc,rfl⟩
    refine ⟨a,ha,T,ht,?_⟩
    have hq : StopTail.IsLaw 1 (fun _ => 1) := by constructor <;> simp
    rw [← s.fixed_combine a u hq r (fun _ => c) (fun _ => h)]
    refine Design.node (b := s.fixed a) (child := fun _ => T) u hq r
      (fun _ => c) ?_ (G := fun _ => h) (fun _ => hd)
    change r ^ 2 + ∑ _ : Fin 1, c ^ 2 ≤ 1
    simpa using hc
  · rintro ⟨a,ha,T,ht,hd⟩
    change Design (.node (s.fixed a) (fun _ => T)) z at hd
    cases hd with
    | @node _ _ u q hq r c hw G hn =>
      change Fin 1 → ℝ at c
      change Fin 1 → E →L[ℝ] ℝ at G
      refine ⟨_,⟨a,ha,u,rfl⟩, G 0, ⟨T,ht,hn (0 : Fin 1)⟩,r,c 0,?_,(s.fixed_combine a u hq r c G).symm⟩
      change r ^ 2 + ∑ i : Fin 1, c i ^ 2 ≤ 1 at hw
      simpa using hw

end Segment
#print axioms Segment.front_compact
#print axioms Segment.fixed_combine
#print axioms Segment.front_iff
end QuantumLearning.StopBridge
