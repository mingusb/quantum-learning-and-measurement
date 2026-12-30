import ResetBridgeReuseState

/-!
# Downstream distance including adaptive schedules
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

open scoped Kronecker
open Precision

variable {α ι Ω : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype Ω]
  {L : Set (List ℕ)} {l : List ℕ} {P : Ω → Mat n → ℝ}

variable {d : Ω → ℝ}


def errors (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (X Y : Mat n) : Set ℝ :=
  {z | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Mat n → ℝ) (d : Ω → ℝ),
    Downstream V L P ∧ (∀ y, d y ∈ Set.Icc (0:ℝ) 1) ∧
      |expect P d Y - expect P d X| = z}

def distance (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (X Y : Mat n) :=
  sSup (errors V L X Y)

omit [Nonempty n] in
lemma errors_le (hx : proc V X) (hy : proc V Y) : (1:ℝ) ∈ upperBounds (errors V L X Y) := by
  rintro _ ⟨_,_,_,_,hp,hd,rfl⟩
  exact hp.trivial hx hy hd

omit [Nonempty n] in
theorem distance_range (hx : proc V X) (hy : proc V Y) (L : Set (List ℕ)) :
    distance V L X Y ∈ Set.Icc 0 1 := by
  refine ⟨Real.sSup_nonneg ?_,Real.sSup_le (fun _ he => errors_le hx hy he) zero_le_one⟩
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  exact abs_nonneg _

omit [Nonempty n] in
theorem Downstream.le_distance (h : Downstream V L P) (hx : proc V X) (hy : proc V Y)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    |expect P d Y - expect P d X| ≤ distance V L X Y :=
  le_csSup ⟨_,errors_le hx hy⟩ ⟨Ω,inferInstance,P,d,h,hd,rfl⟩

omit [Nonempty n] in
theorem distance_comm (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (X Y : Mat n) :
    distance V L X Y = distance V L Y X := by
  unfold distance errors
  simp only [abs_sub_comm (expect _ _ Y)]

omit [Nonempty n] in
theorem distance_triangle (hx : proc V X) (hy : proc V Y) (hz : proc V Z)
    (L : Set (List ℕ)) :
    distance V L X Z ≤ distance V L X Y + distance V L Y Z := by
  refine Real.sSup_le ?_ (add_nonneg (distance_range hx hy L).1 (distance_range hy hz L).1)
  rintro _ ⟨_,_,P,d,h,hd,rfl⟩
  rw [add_comm (distance V L X Y)]
  exact (abs_sub_le (expect P d Z) (expect P d Y) (expect P d X)).trans
    (add_le_add (h.le_distance hy hz hd) (h.le_distance hx hy hd))

theorem segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hb : 0 < b) (hw : 0 ≤ w) (hl : Paths b L w) :
    distance V L X Y ≤ min 1 (√(10*w)*proxy V X Y b) := by
  refine Real.sSup_le ?_ (le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (proxy_nonneg V X Y b)))
  rintro _ ⟨_,_,_,_,hp,hd,rfl⟩
  exact hp.comparison hv hx hy hb hw hl hd

end Reuse
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Reuse.distance_triangle
#print axioms QuantumLearning.Reset.Reuse.segment
