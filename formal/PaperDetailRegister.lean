import StopBridgeOrdering

/-!
# The two variance multipliers for four simultaneous targets
-/

noncomputable section
namespace QuantumLearning.PaperDetail

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open _root_.Phase.MemorySchedule

private theorem sqrt_bracket {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : a^2 < x) (hu : x < b^2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx : 0 < x := lt_of_le_of_lt (sq_nonneg a) hl
  constructor
  · exact (Real.lt_sqrt ha.le).mpr hl
  · exact (Real.sqrt_lt hx.le hb.le).mpr hu

theorem memory_table :
    1.4135 < 36 / precision 4 [1,2] ∧
    36 / precision 4 [1,2] < 1.4145 ∧
    1.4365 < 36 / precision 4 [2,1] ∧
    36 / precision 4 [2,1] < 1.4375 ∧
    36 / precision 4 [1,2] < 36 / precision 4 [2,1] := by
  rw [Four.forward, Four.backward]
  obtain ⟨a,b⟩ := sqrt_bracket (a:=1.41421) (b:=1.41422) (x:=2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c,d⟩ := sqrt_bracket (a:=1.73205) (b:=1.73206) (x:=3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e,f⟩ := sqrt_bracket (a:=3.69551) (b:=3.69553) (x:=8+4*Real.sqrt 2)
    (by norm_num) (by norm_num) (by linarith only [a]) (by linarith only [b])
  have u : 0 < 22+2*Real.sqrt 3 := by positivity
  have v : 0 < 12+4*Real.sqrt 2+2*Real.sqrt (8+4*Real.sqrt 2) := by positivity
  refine ⟨(lt_div_iff₀ u).mpr ?_, (div_lt_iff₀ u).mpr ?_, (lt_div_iff₀ v).mpr ?_,
      (div_lt_iff₀ v).mpr ?_, (div_lt_div_iff₀ u v).mpr ?_⟩ <;> linarith

end QuantumLearning.PaperDetail

#print axioms QuantumLearning.PaperDetail.memory_table

