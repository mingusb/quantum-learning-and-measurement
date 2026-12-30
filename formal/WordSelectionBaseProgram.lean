import WordSelectionProgram

/-!
# Choosing a starting velocity by a single matrix optimization
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
    {r b K : ℝ}

def baseProgram (S : Submodule ℝ (Mat n)) (V D : Mat n) (b : ℝ) :=
  0 ≤ b ∧ ∃ W, D = W*Vᴴ+V*Wᴴ ∧ MatrixBound S b W

variable [Nonempty n]

theorem base_minimum (hv : traceless S) (hV : X = V*Vᴴ) (hD : D = W*Vᴴ+V*Wᴴ) :
    IsLeast {b | baseProgram S V D b} (jOne S X D / 4) := by
  have hh := jOne_nonneg hv hV hD
  obtain ⟨B,he,hb⟩ := base_exists hv hV hD
  refine ⟨⟨by positivity,B,he,(block_iff hv (by positivity)).mpr ?_⟩,?_⟩
  · simpa [div_pow,Real.sq_sqrt hh, show (2:ℝ)^2=4 by norm_num] using hb
  rintro t ⟨ht,C,hC,h⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm t]
  exact jOne_upper hv hV hC (fun F hf =>
    mul_le_mul_of_nonneg_left ((block_iff hv ht).mp h F hf) (by norm_num))

theorem base_from_minimum (hv : traceless S) (hV : X = V*Vᴴ)
    (he : D = W*Vᴴ+V*Wᴴ) (hp : MatrixBound S b W)
    (hm : IsLeast {t | baseProgram S V D t} b) : Base S X D V W := by
  have hh := jOne_nonneg hv hV he
  have hb := hm.unique (base_minimum hv hV he)
  exact ⟨he,fun F hf => ((block_iff hv hm.1.1).mp hp F hf).trans_eq (by
    rw [hb,div_pow,Real.sq_sqrt hh]; ring)⟩

end QuantumLearning.WordSelection

#print axioms QuantumLearning.WordSelection.base_minimum
#print axioms QuantumLearning.WordSelection.base_from_minimum

