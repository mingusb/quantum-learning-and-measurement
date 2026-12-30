import ResetBridgePolar

/-!
# Scalar simulation at every nuisance coordinate
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Phase _root_.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {B C : Procedures E} {F H : E → ℝ}
variable {K T : Set (E →L[ℝ] ℝ)} {g : E →L[ℝ] ℝ} {Y : Ω → ℝ}


variable {b : ℝ}

def nominal (P : Ω → E → ℝ) (Y : Ω → ℝ) := ∑ i, Y i * P i 0

lemma nominal_eq (P : Ω → E → ℝ) (Y : Ω → ℝ) :
    nominal P Y = StopBridge.mean Y (observe 0 P) 0 := by
  simp only [nominal,StopBridge.mean,observe,StopBridge.line,zero_smul]

theorem Reports.restore (h : Reports P Y g b) (hl : Law P) (a : ℝ) :
    nominal P (fun i => Y i + a) = a ∧ Calibrated P (fun i => Y i + a) g ∧
    risk P (fun i => Y i + a) ≤ b := by
  have he (v : E) : StopBridge.mean (fun i => Y i + a) (observe v P) =
      fun t => StopBridge.mean Y (observe v P) t + a := by
    ext t
    simp only [StopBridge.mean,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      hl.observed_total,mul_one]
  have hz : StopBridge.mean (fun i => Y i + a) (observe 0 P) 0 = a := by
    rw [he]
    change StopBridge.mean Y (observe 0 P) 0 + a = a
    rw [← nominal_eq,nominal,h.1,zero_add]
  refine ⟨(nominal_eq _ _).trans hz,?_,?_⟩
  · intro v
    rw [he]
    exact (h.2.1 v).add_const a
  · simpa only [risk,StopBridge.variance,hz,add_sub_cancel_right,observe,
      StopBridge.line,zero_smul,StopBridge.second] using h.2.2

structure Simulation (P : Ω → E → ℝ) (B : Procedures E) (b : ℝ) : Prop where
  law : Law P
  nonneg : 0 ≤ b
  run : ∀ (Y : Ω → ℝ) (g : E →L[ℝ] ℝ), Calibrated P Y g →
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → E → ℝ) (Z : ι → ℝ),
      Draw B ι Q ∧ Law Q ∧ Reports Q Z g (b * risk P Y)

theorem Body.simulation [FiniteDimensional ℝ E] (h : Body B F K) (hp : LawBound P H)
    (hb : 0 ≤ b) (hf : ∀ v, H v ≤ b * F v) :
    Simulation P B b := by
  refine ⟨hp.toLaw,hb,?_⟩
  intro Y g hy
  have hr := hp.risk_nonnegative Y
  apply h.program (mul_nonneg hb hr)
  intro v
  exact (hp.score hy v).trans ((mul_le_mul_of_nonneg_left (hf v) hr).trans_eq
    (by ring))

theorem Simulation.scalar (h : Simulation P B b) (hy : Calibrated P Y g) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → E → ℝ) (Z : ι → ℝ),
      Draw B ι Q ∧ Law Q ∧ nominal Q Z = nominal P Y ∧
      Calibrated Q Z g ∧ risk Q Z ≤ b * risk P Y := by
  obtain ⟨ι,_,Q,Z,hd,hl,hm⟩ := h.run Y g hy
  exact ⟨_,_,_,_,hd,hl,hm.restore hl (nominal P Y)⟩

theorem draw_transfer (h : Draw B Ω P)
    (hb : ∀ {ι : Type} [Fintype ι] {Q : ι → E → ℝ}, B ι Q → C ι Q) :
    Draw C Ω P := by
  cases h with
  | mix hc hw ht hd => exact .mix hc hw ht (fun i => hb (hd i))

theorem Simulation.transfer (h : Simulation P B b)
    (hb : ∀ {ι : Type} [Fintype ι] {Q : ι → E → ℝ}, B ι Q → C ι Q) :
    Simulation P C b := by
  refine ⟨h.law,h.nonneg,?_⟩
  intro Y g hy
  obtain ⟨ι,_,Q,Z,hd,hl,hm⟩ := h.run Y g hy
  exact ⟨_,_,_,_,draw_transfer hd hb,hl,hm⟩

end Precision
end QuantumLearning.Reset

#print axioms QuantumLearning.Reset.Precision.Reports.restore
#print axioms QuantumLearning.Reset.Precision.Body.simulation
#print axioms QuantumLearning.Reset.Precision.Simulation.scalar
#print axioms QuantumLearning.Reset.Precision.Simulation.transfer
