import PaperWitnessDevices
import WordDistanceConfidence

/-!
S9 on the same two words. Use an attaining binary test as the
competitor. Its two laws differ, so some positive number of
repetitions achieves an error of at most one third. Apply both
the distance and error conclusions to runs with positive length.
-/

open Matrix Phase Filter
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.PaperWitness.Confidence
open WordDistance WordFamily Devices
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem separated {e : Record} (hv : e.valid) (hne : e.p ≠ e.q) : 0 < e.h := by
  refine lt_of_le_of_ne (Record.range hv).1 ?_
  intro h
  apply hne
  funext i
  have ha := root_sum hv.1 hv.2
  change (∑ j, (Real.sqrt (e.q j) - Real.sqrt (e.p j))^2) = 2*e.h at ha
  rw [← h,mul_zero] at ha
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ha i
    (Finset.mem_univ _)
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  exact ((Real.sq_sqrt (hv.1.1 i)).symm.trans
    ((congrArg (· ^ 2) he.symm).trans (Real.sq_sqrt (hv.2.1 i))))

theorem competition :
    ∃ e : Record, Wide words S X Y e ∧ e.valid ∧ 0 < e.h := by
  obtain ⟨H,ht,ha⟩ := WordBinary.familyT_attained words traceFree X Y
  have hw := wide ht X Y
  have hv := hw.valid (physical (-(1/2))) (physical (1/2))
  refine ⟨_,hw,hv,separated hv ?_⟩
  intro he
  have hp : WordBinary.accept words H X = WordBinary.accept words H Y :=
    Finset.sum_congr rfl (fun w _ => congrFun he ⟨w,true⟩)
  rw [hp,sub_self,abs_zero] at ha
  exact binary_pos.ne ha

theorem enough {e : Record} (hv : e.valid) (hp : 0 < e.h) :
    ∃ n : ℕ, 0 < n ∧ (e.copies n).err ≤ 1/3 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (Record.range hv).2) (sub_lt_self _ hp)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2/3)))).exists
  have hb := Record.err_le (Record.copies_valid hv n)
  rw [Record.copies_h hv] at hb
  exact ⟨n,hn,by linarith only [he,hb]⟩

theorem chosen :
    ∃ d : Record, Available words S X Y d ∧ d.valid ∧ 0 < d.h ∧
      ∃ (n : ℕ) (r : Record), 0 < n ∧ Run (Wide words S X Y) n r ∧
        r.err ≤ 1/3 ∧ r.h ≤ 100*(d.copies n).h ∧ (d.copies (139*(7*n))).err ≤ 1/3 := by
  obtain ⟨d,hd,hv,ha⟩ := every_confidence (X := X) (Y := Y)
    words traceFree (physical (-(1/2))) (physical (1/2))
  obtain ⟨e,he,hv',hp⟩ := competition
  have h1 := (ha 1 _ (repeated he 1)).1
  rw [Record.copies_h hv',Record.copies_h hv,pow_one,pow_one] at h1
  obtain ⟨n,hn,hε⟩ := enough hv' hp
  have hr := repeated he n
  obtain ⟨hl,hu⟩ := ha n _ hr
  refine ⟨d,hd,hv,by linarith only [hp,h1],n,_,hn,hr,hε,hl,?_⟩
  refine (hu (1/3) le_rfl hε).1 _ le_rfl ?_
  have hq := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by omega : 1 ≤ 7*n)
  exact hq.trans (by norm_num)

#print axioms separated
#print axioms competition
#print axioms enough
#print axioms chosen

end QuantumLearning.PaperWitness.Confidence
