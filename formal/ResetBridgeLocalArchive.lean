import ResetBridgeSurface
import ResetBridgeSandwich

/-!
# Directional information of a laboratory with arbitrary quantum outputs
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


/-- A fresh block is an arbitrary completely positive output map.
Only its total effect is constrained, on all deterministic products. -/
def blocks (V : Submodule ℝ (Mat n)) (f : E → Mat n) : Declared.Blocks ℕ E :=
  fun m α _ _ Y => ∃ C : Operation (Fin m → n) α, normalized V (C.pull 1) ∧
    Y = fun x => C.push (copies m (f x))

def Laboratory (V : Submodule ℝ (Mat n)) (f : E → Mat n) (L : Set (List ℕ))
    (P : Ω → E → ℝ) := Declared.Physical (blocks V f) L P

theorem Surface.bounded (h : Surface V f A) (v : E) :
    Declared.Bounded (blocks V f) v (allInfo V f A v) := by
  rintro m α _ _ Y ⟨C,ht,rfl⟩
  let T := fun t => copies m (StopBridge.line v f t)
  have hr : Regular T :=
    ⟨fun t => copies_psd _ (h.valid (t • v)).1,(copies_derivative (h.slope v) m).differentiableAt⟩
  refine ⟨C.regular hr,?_,?_⟩
  · intro t
    change (C.push (T t)).trace.re = 1
    rw [C.trace_push]
    exact congrArg Complex.re (ht (fun _ => f (t • v)) (fun _ => h.valid _))
  · obtain ⟨H,hH,he⟩ := (C.regular hr).measured
    have hg : ∀ i, (C.pull (H i)).PosSemidef := fun i => C.pull_psd (hH.positive i)
    have hn : normalized V (∑ i, C.pull (H i)) := by
      rwa [C.pull_sum H,hH.total]
    change qfi (C.push ∘ T) ≤ _
    rw [← he]
    have eq : read H (C.push ∘ T) = observe v (outcomes (fun i => C.pull (H i)) f) :=
      funext fun i => funext fun t => (C.read_pull H T i t).symm
    rw [eq]
    exact h.outcome_bound hg hn v

def best (L : Set (List ℕ)) (u : ℕ → ℝ) := sSup (Declared.cost u '' L)

theorem greatest (hl : Schedules M L) (u : ℕ → ℝ) :
    IsGreatest (Declared.cost u '' L) (best L u) := by
  have hn : hl.finite.toFinset.Nonempty := by
    obtain ⟨l,h⟩ := hl.nonempty
    exact ⟨l,hl.finite.mem_toFinset.mpr h⟩
  obtain ⟨l,hs,hmax⟩ := hl.finite.toFinset.exists_max_image (Declared.cost u) hn
  have ht : IsGreatest (Declared.cost u '' L) (Declared.cost u l) := by
    refine ⟨⟨l,hl.finite.mem_toFinset.mp hs,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hmax t (hl.finite.mem_toFinset.mpr ht)
  rwa [best,ht.csSup_eq]

lemma cost_upper (hl : Schedules M L) (h : l ∈ L) (u : ℕ → ℝ) :
    Declared.cost u l ≤ best L u := (greatest hl u).2 ⟨l,h,rfl⟩

theorem Laboratory.law (h : Surface V f A) (hl : Schedules M L) (hp : Laboratory V f L P) :
    LawBound P (fun v => best L (allInfo V f A v)) :=
  Declared.Physical.lawBound hp h.bounded (fun _ _ hs => cost_upper hl hs _)

def archiveValues (V : Submodule ℝ (Mat n)) (f : E → Mat n) (L : Set (List ℕ)) (v : E) :=
  {z | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ), Laboratory V f L P ∧ z = earned P v}

def optimum (V : Submodule ℝ (Mat n)) (f : E → Mat n) (L : Set (List ℕ)) (v : E) :=
  sSup (archiveValues V f L v)

theorem upper (h : Surface V f A) (hl : Schedules M L) (v : E) :
    best L (allInfo V f A v) ∈ upperBounds (archiveValues V f L v) := by
  rintro _ ⟨Ω,_,P,hp,rfl⟩
  exact (hp.law h hl).info v

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Surface.bounded
#print axioms QuantumLearning.Reset.Precision.Laboratory.law
#print axioms QuantumLearning.Reset.Precision.upper
