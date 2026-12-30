import ResetBridgePredictOptimal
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

def archive (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) : Procedures (Mat A) :=
  fun _ _ Q => Records.Future V L Q

def stopped (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) : Procedures (Mat A) :=
  fun _ _ Q => Renewal.Broad V L Q

omit [Nonempty A] in
theorem archive_law (hx : proc V X) (L : Set (List ℕ)) : Laws (archive V L) X := by
  intro Ω _ P h
  obtain ⟨Q,hq,he,_⟩ := Records.Future.reduce h hx hx
  simpa only [he] using hq.law hx

omit [Nonempty A] in
theorem stopped_law (hx : proc V X) (hl : Schedules m L) : Laws (stopped V L) X := by
  intro Ω _ P h
  obtain ⟨Q,hq,he,_⟩ := Renewal.Broad.endpoints h hl hx hx
  simpa only [he] using hq.law hx

omit [Nonempty A] in
theorem archive_iff (hx : proc V X) (hy : proc V Y) (he : 0 ≤ ε) :
    Accuracy (archive V L) X Y ε ↔ distance V L X Y ≤ ε := by
  rw [← Records.exact_distance hx hy]
  constructor
  · intro h
    refine Real.sSup_le ?_ he
    rintro _ ⟨Ω,_,P,d,hp,hd,rfl⟩
    exact h.bound (P := P) hp hd
  rw [Records.exact_distance hx hy]
  rintro h _ ⟨Ω,_,P,d,hp,hd,rfl⟩
  exact (Records.Future.bound hp hx hy hd).trans h

omit [Nonempty A] in
theorem stopped_iff (hx : proc V X) (hy : proc V Y) (hl : Schedules m L) (he : 0 ≤ ε) :
    Accuracy (stopped V L) X Y ε ↔ Renewal.dstop V L X Y ≤ ε := by
  constructor
  · intro h
    rw [Renewal.dstop,← Renewal.errors_eq hl hx hy]
    refine Real.sSup_le ?_ he
    rintro _ ⟨Ω,_,P,d,hp,hd,rfl⟩
    exact h.bound (P := P) hp hd
  rintro h _ ⟨Ω,_,P,d,hp,hd,rfl⟩
  exact (Renewal.Broad.bound hp hl hx hy hd).trans h

theorem segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hb : 0 < b) (hw : 0 ≤ w) (hl : Paths b L w) :
    Certified (archive V L) X Y (min 1 (√(10*w)*proxy V X Y b)) := by
  refine ⟨archive_law hx _,archive_law hy _,?_⟩
  exact (archive_iff hx hy (le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (proxy_nonneg _ _ _ _)))).mpr
    (Reuse.segment hv hx hy hb hw hl)

theorem renew_segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hl : Schedules m L) (hb : 0 < b) :
    Certified (stopped V L) X Y (min 1 (√(60*Renewal.price m b L)*proxy V X Y b)) := by
  refine ⟨stopped_law hx hl,stopped_law hy hl,?_⟩
  exact (stopped_iff hx hy hl (le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (proxy_nonneg _ _ _ _)))).mpr
    (Renewal.segment hv hx hy hl hb)

end QuantumLearning.Reset.CalibrationDecisions

#print axioms QuantumLearning.Reset.CalibrationDecisions.archive_law
#print axioms QuantumLearning.Reset.CalibrationDecisions.stopped_law
#print axioms QuantumLearning.Reset.CalibrationDecisions.archive_iff
#print axioms QuantumLearning.Reset.CalibrationDecisions.stopped_iff
#print axioms QuantumLearning.Reset.CalibrationDecisions.segment
#print axioms QuantumLearning.Reset.CalibrationDecisions.renew_segment
