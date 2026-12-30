import StopBridgeCoinRisk

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Coin
open Declared

def fair (_ : Bool) : ℝ := 1/2

theorem fair_report (L : ℕ) (h : 0 < L) :
    ∃ (Ω : Bool → Type) (_ : ∀ i, Fintype (Ω i))
        (P : ∀ i, Ω i → E → ℝ) (Y : ∀ i, Ω i → ℝ),
      (∀ i, (pulses L h).Series (path L i) (Ω i) (P i) (Y i)) ∧
      whole L h (schedules L) _ (mixed fair P) ∧
      Calibrated (mixed fair P) (fun z => 2 / energy L * tagged Y z) g ∧
      risk (mixed fair P) (fun z => 2 / energy L * tagged Y z) = 4 / energy L := by
  choose Ω f P Y hs using fun i => (pulses L h).exists_series (path L i)
  have hw : ∀ i, 0 < fair i := fun _ => by norm_num [fair]
  have ht : ∑ i, fair i = 1 := by norm_num [Fintype.sum_bool,fair]
  have hm := Measured.mix (fun i => (hs i).realized.2) (fun i => (hw i).le) ht
  have hr := hm.scale (2 / energy L)
  have hp := energy_pos L h
  refine ⟨Ω,f,P,Y,hs,?_,hr.calibrated ?_,hr.risk_eq.trans ?_⟩
  · apply ((schedules L).flexible (pulses L h).segments).allows
    refine Draw.mix ?_ hw ht (fun i => (hs i).simple ⟨i,rfl⟩)
    simp [E,Module.finrank_prod]
  · intro v
    simp only [Fintype.sum_bool,fair,signal,target]
    field_simp
    simp only [response,ite_true,Bool.false_eq_true,ite_false,energy]
    ring
  · simp only [Fintype.sum_bool,fair,cost]
    field_simp
    ring

#print axioms fair_report
end Coin
end QuantumLearning.StopBridge
