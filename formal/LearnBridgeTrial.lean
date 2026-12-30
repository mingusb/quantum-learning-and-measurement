import LearnBridgeLeadMean

/-!
# Supremal one-bit advantage for isolated commuting-axis controls
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}
variable {p q : ℕ} {J : Letters n} {s : Fin n → Bool}
  {g : Fin n → ℝ → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : Bath F a} {δ : ℝ}

structure Experiment where
  n : ℕ
  m : ℕ
  m_pos : 0 < m
  labels : Letters n
  placement : Fin n → Bool
  whereCell : Cells n m
  separate : Function.Injective whereCell
  signal : Fin n → ℝ → ℝ
  legal : Legal signal
  imag : Bool
  strength : ℝ
  small : |strength| ≤ 1

def Experiment.run (P : Experiment) (hT : 0 < T) (M : Bath E a) :=
  probability (program M P.labels P.placement hT P.whereCell P.legal) M.e P.imag P.strength

theorem Experiment.bounds (P : Experiment) (hT : 0 < T) (M : Bath E a) :
    P.run hT M ∈ Set.Icc (0:ℝ) 1 := probability_bounds _ M.unit _ P.small

def advantages (hT : 0 < T) (M : Bath E a) (N : Bath F a) :=
  insert (0:ℝ) (Set.range fun P : Experiment => |P.run hT M - P.run hT N|)

def distance (hT : 0 < T) (M : Bath E a) (N : Bath F a) := sSup (advantages hT M N)

theorem advantage_le (hT : 0 < T) {y : ℝ} (hy : y ∈ advantages hT M N) : y ≤ 1 := by
  rcases hy with rfl | ⟨P,rfl⟩
  · exact zero_le_one
  obtain ⟨hm,hm'⟩ := P.bounds hT M
  obtain ⟨hn,hn'⟩ := P.bounds hT N
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem distance_nonneg (hT : 0 < T) (M : Bath E a) (N : Bath F a) :
    0 ≤ distance hT M N :=
  le_csSup ⟨1, fun _ h => advantage_le hT h⟩ (Set.mem_insert _ _)

theorem distance_le (hT : 0 < T) (hδ : 0 ≤ δ)
    (h : ∀ P : Experiment, |P.run hT M - P.run hT N| ≤ δ) : distance hT M N ≤ δ := by
  refine csSup_le ⟨_, Set.mem_insert _ _⟩ ?_
  rintro y (rfl | ⟨P,rfl⟩)
  · exact hδ
  exact h P

theorem distance_le_one (hT : 0 < T) (M : Bath E a) (N : Bath F a) :
    distance hT M N ≤ 1 :=
  csSup_le ⟨_, Set.mem_insert _ _⟩ fun _ h => advantage_le hT h

theorem run_le_distance (hT : 0 < T) (M : Bath E a) (N : Bath F a) (P : Experiment) :
    |P.run hT M - P.run hT N| ≤ distance hT M N :=
  le_csSup ⟨1, fun _ h => advantage_le hT h⟩ (Or.inr ⟨P,rfl⟩)

theorem bit_control (hT : 0 < T) (h : distance hT M N ≤ δ) (J : Letters n)
    (s : Fin n → Bool) (hm : 0 < m) {r : Cells n m} (hr : Function.Injective r)
    (hg : Legal g) :
    BitGap (program M J s hT r hg) (program N J s hT r hg) M.e N.e δ := by
  intro imag x hx
  exact (run_le_distance hT M N ⟨n,m,hm,J,s,r,hr,g,hg,imag,x,hx⟩).trans h

#print axioms Experiment.bounds
#print axioms distance_le_one
#print axioms bit_control

end QuantumLearning.Control.Probe
