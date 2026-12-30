import ResetBridgePredictAllow
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}

theorem full_test (hv : traceless V) (hp : tests V id m Ω P)
    (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) (X Y : Mat A) :
    |expect P d Y - expect P d X| ≤ tAll V m X Y := by
  obtain ⟨H,hp,ht,rfl⟩ := hp
  let E := ∑ i, d i • H i
  let K := ∑ i, (1-d i) • H i
  have hj : Phase.joint V E K := by
    refine ⟨Matrix.posSemidef_sum _ (fun i _ => (hp i).smul (hd i).1),
      Matrix.posSemidef_sum _ (fun i _ => (hp i).smul (sub_nonneg.mpr (hd i).2)),?_⟩
    simpa [E,K,← Finset.sum_add_distrib,← add_smul] using ht
  have hh (X : Mat A) : expect (outcomes H id) d X = rp E (copies m X) := by
    unfold E
    rw [rp_comm,rp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [rp_smul,rp_comm];rfl
  rw [hh,hh]
  exact hj.le_tAll hv X Y

theorem full_upper (hv : traceless V) (hl : Schedules m L) (X Y : Mat A) :
    Renewal.dstop V L X Y ≤ tAll V m X Y := by
  obtain ⟨_,_,_,he⟩ := tAll_attained m hv X Y
  refine Real.sSup_le ?_ (he ▸ abs_nonneg _)
  rintro _ ⟨_,_,_,_,hp,hd,rfl⟩
  exact full_test hv (hp.test hl) hd X Y

theorem full_equal (hv : traceless V) (hx : proc V X) (hy : proc V Y) (hm : 0 < m) :
    distance V {[m]} X Y = tAll V m X Y ∧ Renewal.dstop V {[m]} X Y = tAll V m X Y := by
  have hl : Schedules m {[m]} := ⟨Set.singleton_nonempty _,by simp,by simpa⟩
  have ha := distance_le_stopped hx hy {[m]}
  have hb := full_upper hv hl X Y
  have hc := block_lower hv hx hy m
  exact ⟨le_antisymm (ha.trans hb) hc,le_antisymm hb (hc.trans ha)⟩

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.full_test
#print axioms QuantumLearning.Reset.CalibrationDecisions.full_upper
#print axioms QuantumLearning.Reset.CalibrationDecisions.full_equal
