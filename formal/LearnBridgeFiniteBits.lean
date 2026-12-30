import LearnBridgeLabMatch

/-!
# One-bit distance using finite physical schedules only
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
open Mesh
variable {T δ : ℝ} {n m : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : Bath F a} {q p : ℕ}

structure Bit (T : ℝ) where
  setting : Lab 0 T
  quadrature : Bool

def Bit.read (S : Bit T) (M : Bath E a) := S.setting.bit S.quadrature M

theorem Bit.bounds (S : Bit T) (M : Bath E a) : S.read M ∈ Set.Icc (0:ℝ) 1 :=
  S.setting.bit_bounds _ M

def readings (T : ℝ) (M : Bath E a) (N : Bath F a) :=
  insert (0:ℝ) (Set.range fun S : Bit T => |S.read M - S.read N|)

def oneBit (T : ℝ) (M : Bath E a) (N : Bath F a) := sSup (readings T M N)

theorem reading_le {y : ℝ} (hy : y ∈ readings T M N) : y ≤ 1 := by
  rcases hy with rfl | ⟨S,rfl⟩
  · exact zero_le_one
  obtain ⟨hm,hm'⟩ := S.bounds M
  obtain ⟨hn,hn'⟩ := S.bounds N
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem oneBit_nonneg (T : ℝ) (M : Bath E a) (N : Bath F a) : 0 ≤ oneBit T M N :=
  le_csSup ⟨1, fun _ h => reading_le h⟩ (Set.mem_insert _ _)

theorem oneBit_le (hδ : 0 ≤ δ) (h : ∀ S : Bit T, |S.read M - S.read N| ≤ δ) :
    oneBit T M N ≤ δ := by
  refine csSup_le ⟨_, Set.mem_insert _ _⟩ ?_
  rintro y (rfl | ⟨S,rfl⟩)
  · exact hδ
  exact h S

theorem oneBit_le_one (T : ℝ) (M : Bath E a) (N : Bath F a) : oneBit T M N ≤ 1 :=
  csSup_le ⟨_, Set.mem_insert _ _⟩ fun _ h => reading_le h

theorem Bit.advantage (S : Bit T) (M : Bath E a) (N : Bath F a) :
    |S.read M - S.read N| ≤ oneBit T M N :=
  le_csSup ⟨1, fun _ h => reading_le h⟩ (Or.inr ⟨S,rfl⟩)

theorem finite_dominates (ha : 0 ≤ a) (hT : 0 < T) (M : Bath E a) (N : Bath F a) :
    Probe.distance hT M N ≤ oneBit T M N := by
  refine distance_le hT (oneBit_nonneg _ _ _) ?_
  intro P
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L,hL⟩ := finite_experiment P hT ha hε
  have ha := bit_approximation P hT hL M
  have hb := bit_approximation P hT hL N
  have hc : |L.bit P.imag M - L.bit P.imag N| ≤ oneBit T M N :=
    Bit.advantage ⟨L,P.imag⟩ _ _
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith

theorem finite_tests (ha : 0 ≤ a) (hT : 0 < T) (hd : oneBit T M N ≤ δ) :
    AllTests T δ M N := all_tests ha hT ((finite_dominates ha hT M N).trans hd)

#print axioms Bit.advantage
#print axioms finite_dominates
#print axioms finite_tests

end QuantumLearning.Control.Spin
