import LearnBridgeBorn

/-!
# Supremum over accessible spaces, controlled paths, and acceptance maps
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}

structure Trial where
  H : Type
  G : Type
  [normH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [normG : NormedAddCommGroup G]
  [innerG : InnerProductSpace ℂ G]
  setting : Setting H G

attribute [instance] Trial.normH Trial.innerH Trial.normG Trial.innerG

def Trial.read (S : Trial) (T : ℝ) (M : Bath E a) := S.setting.born T M

def outcomes (T : ℝ) (M : Bath E a) (N : Bath F a) :=
  insert (0 : ℝ) (Set.range fun S : Trial => |S.read T M - S.read T N|)

def dyson (T : ℝ) (M : Bath E a) (N : Bath F a) := sSup (outcomes T M N)

theorem outcome_truncated (ha : 0 < a) (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ outcomes T M N) :
    Truncation T M N r := by
  rcases hr with he | ⟨S,rfl⟩
  · rw [he]
    exact fun m => add_nonneg (partialGap_nonneg _ _ _ _) (tailError_nonneg ha.le hT _)
  exact S.setting.born_truncation ha hT M N

theorem outcomes_bounded (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) :
    BddAbove (outcomes T M N) :=
  ⟨partialGap T M N 1 + tailError a T 1, fun _ hr => outcome_truncated ha hT hr 1⟩

theorem dyson_nonneg (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) :
    0 ≤ dyson T M N :=
  le_csSup (outcomes_bounded ha hT M N) (Set.mem_insert _ _)

theorem read_le_dyson (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) (S : Trial) :
    |S.read T M - S.read T N| ≤ dyson T M N :=
  le_csSup (outcomes_bounded ha hT M N) (Or.inr ⟨S,rfl⟩)

theorem dyson_le {d : ℝ} (hd : 0 ≤ d) (h : ∀ S : Trial, |S.read T M - S.read T N| ≤ d) :
    dyson T M N ≤ d := by
  refine csSup_le ⟨_,Set.mem_insert _ _⟩ ?_
  rintro _ (rfl | ⟨S,rfl⟩)
  · exact hd
  exact h _

theorem dyson_truncation (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) :
    Truncation T M N (dyson T M N) := fun m =>
  csSup_le ⟨_,Set.mem_insert _ _⟩ (fun _ hr => outcome_truncated ha hT hr m)

variable [CompleteSpace E] [CompleteSpace F]
open Filter
open scoped Topology

theorem dyson_inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ M : Bath E a, ∀ N : Bath F a,
      AllTests T δ M N → dyson T M N ≤ modulus δ := by
  filter_upwards [inverse (E := E) (F := F) ha hT] with δ h
  exact fun M N ht => h M N _ ht (dyson_truncation ha hT.le M N)

theorem dyson_zero (ha : 0 < a) (hT : 0 < T) (ht : AllTests T 0 M N) :
    dyson T M N = 0 := inverse_zero ha hT (dyson_nonneg ha hT.le _ _) ht
      (dyson_truncation ha hT.le M N)

#print axioms dyson_truncation
#print axioms dyson_inverse
#print axioms dyson_zero

end QuantumLearning.Control
