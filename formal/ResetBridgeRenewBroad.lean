import ResetBridgeRenewReduce
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}

def broadErrors (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (X Y : Mat A) : Set ℝ :=
  {z | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Mat A → ℝ) (d : Ω → ℝ),
    Broad V L P ∧ (∀ y, d y ∈ Set.Icc (0:ℝ) 1) ∧
      |expect P d Y - expect P d X| = z}

omit [Nonempty A] in
theorem Broad.expectation (h : Broad V L P) (hs : Schedules m L)
    (hx : proc V X) (hy : proc V Y) (d : Ω → ℝ) :
    ∃ Q, Future V L Q ∧ expect Q d X = expect P d X ∧ expect Q d Y = expect P d Y := by
  obtain ⟨Q,hQ,ha,hb⟩ := h.endpoints hs hx hy
  exact ⟨_,hQ,by simp only [expect,ha],by simp only [expect,hb]⟩

omit [Nonempty A] in
theorem errors_eq (hs : Schedules m L) (hx : proc V X) (hy : proc V Y) :
    broadErrors V L X Y = stopErrors V L X Y := by
  ext z
  constructor
  · rintro ⟨Ω,_,P,d,h,hd,rfl⟩
    obtain ⟨Q,hQ,ha,hb⟩ := h.expectation hs hx hy d
    exact ⟨_,_,Q,d,hQ,hd,by rw [ha,hb]⟩
  rintro ⟨Ω,_,P,d,h,hd,rfl⟩
  exact ⟨_,_,P,d,h.include,hd,rfl⟩

omit [Nonempty A] in
theorem Broad.bound (h : Broad V L P) (hs : Schedules m L)
    (hx : proc V X) (hy : proc V Y) (hd : ∀ y, d y ∈ Set.Icc (0:ℝ) 1) :
    |expect P d Y - expect P d X| ≤ dstop V L X Y := by
  obtain ⟨Q,hQ,ha,hb⟩ := h.expectation hs hx hy d
  rw [← ha,← hb]
  exact hQ.le_dstop hx hy hd

theorem broad_segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hs : Schedules m L) (hb : 0 < b) :
    sSup (broadErrors V L X Y) ≤ min 1 (√(60 * price m b L) * proxy V X Y b) := by
  rw [errors_eq hs hx hy]
  exact segment hv hx hy hs hb

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.errors_eq
#print axioms QuantumLearning.Reset.Renewal.Broad.bound
#print axioms QuantumLearning.Reset.Renewal.broad_segment
