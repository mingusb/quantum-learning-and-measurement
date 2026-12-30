import PaperAuditLabelSeparate

/-!
# The unrestricted bound from conditional label experiments
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Phase _root_.Phase.Stream
open _root_.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

variable {ι n Λ Ω : Type} [Fintype ι] [Fintype Λ] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} (s : ι → Source Λ V)

variable [DecidableEq ι]

variable [Fintype n] [Fintype Ω] {H : Ω → Mat (ι → n)}

theorem information_from_labels (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized (fun _ : ι => V) (∑ y, H y))
    {C d : ι → ℝ} (hC : ∀ i, 0 < C i) (hd : ∀ i, 0 ≤ d i)
    (hK : ∀ i, (s i).K = 1 / C i)
    (hJ : ∀ i, (s i).J = 1 / (1 + C i)) :
    fisher H (basePoint s) (fun i => d i • (s i).D) ≤ GuardedPhase.relaxedValue d C := by
  let X := tensor (basePoint s)
  let D := tangent (basePoint s) (fun i => d i • (s i).D)
  obtain ⟨h,hd₁,hd₂⟩ := information_report (A:=H) X D
  refine GuardedPhase.residual_bound (r := response s (report H h)) hd hC ?_ ?_
  · have he : report H h D = GuardedPhase.signal d (response s (report H h)) := by
      simp only [D,tangent,slot_smul_real,map_sum,map_smul,smul_eq_mul,GuardedPhase.signal,response]
    exact he.symm.trans hd₁
  · intro i
    exact (residual s hh ht hC hK hJ i h).trans_eq hd₂

open QuantumLearning.GuardedPhase (Valid channelSpace channel_traceless noise noise_pos
  noise_identity phaseSpaces nominal phaseDerivative lossRatios velocities unrestricted relaxedValue)
open QuantumLearning.GuardedPhase.Visibility (hidden hidden_information hidden_nominal
  hidden_derivative visible)

theorem by_conditioning {v d : ι → ℝ} (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i) :
    unrestricted v d ≤ relaxedValue d (lossRatios v) := by
  refine Stream.jAll_le (V:=phaseSpaces ι) (fun _ => channel_traceless) ?_
  intro m E hh ht
  have hk (i : ι) : (hidden (hv i)).K = 1 / lossRatios v i := by
    rw [hidden_information,lossRatios,noise,one_div,inv_div]
  have hj (i : ι) : (hidden (hv i)).J = 1 / (1+lossRatios v i) := by
    rw [Source.J,hidden_nominal,hidden_derivative,(visible (hv i)).single,
      lossRatios,one_div,add_comm,noise_identity (hv i)]
  have he := information_from_labels (fun i => hidden (hv i)) hh ht
    (C:=lossRatios v) (fun i => noise_pos (hv i)) hd hk hj
  have hn : basePoint (fun i => hidden (hv i)) = nominal v := by
    funext i
    exact hidden_nominal (hv i)
  simp only [hn,hidden_derivative] at he
  exact he

end QuantumLearning.PaperAudit.Independent

#print axioms QuantumLearning.PaperAudit.Independent.information_from_labels
#print axioms QuantumLearning.PaperAudit.Independent.by_conditioning
