import PaperWitnessDevices
import PaperDetailZero
import ResetBridgeTen
import ResetBridgeLabels
import PhaseProtocols

/-!
S1–S4 for two copies of the same qubit source. A measurement with
nonzero contrast supplies both the block and a normalized joint test.
For the label experiment the two conditional states remain mixed.
-/

open Matrix Phase Phase.Metrology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Devices
open CombFactor WordFamily WordBinary WordSelection
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

abbrev pairGap := Phase.tAll (S 0) 2 (X 0) (Y 0)
abbrev pairInfo := jAll (S 0) 2 (state 0 0) (D 0)

theorem positive_gap : 0 < pairGap := by
  have h₀ := physical (-(1/2)) 0
  have h₁ := physical (1/2) 0
  have hk : 0 < Phase.kappa (S 0) 2 (X 0) (Y 0) := by
    refine lt_of_le_of_ne (kappa_nonneg _ (traceFree 0) h₀ h₁) ?_
    intro h
    exact signal (PaperDetail.zero_contrast (M := 2) (by decide) (traceFree 0) h₀ h₁ h.symm)
  obtain ⟨hl,hu,_⟩ := Phase.sandwich (M := 2) (traceFree 0) (by decide) h₀ h₁
  exact lt_of_lt_of_le (div_pos (lt_min hk (by norm_num)) (by norm_num)) (hl.trans hu)

theorem coherence :
    ∃ (W : Mat Bit) (a b : Arm (P 0)) (H K : Mat (Fin 2 → Bit)),
      cross (S 0) W ∧ a.wiresᴴ * b.wires = (outputDim (P 0) : ℂ) • W ∧
      0 < phaseGap 2 (X 0) (Y 0) W ∧ joint (S 0) H K ∧
      0 < advantage H (X 0) (Y 0) ∧
      ‖(H * copies 2 (Y 0)).trace‖ + ‖(K * copies 2 (Y 0)).trace‖ ≤ 1 := by
  obtain ⟨W,H,K,hw,ht,he,hg⟩ := Phase.quarter (M := 2) (traceFree 0)
    (by decide) (physical (-(1/2)) 0) (physical (1/2) 0)
  obtain ⟨a,b,hab⟩ := arms_realized (input 0) (output 0) hw
  have hp := lt_of_lt_of_le (div_pos positive_gap (by norm_num : (0:ℝ) < 4)) hg
  refine ⟨W,a,b,H,K,hw,hab,hp,ht,hp.trans_eq he.symm,?_⟩
  have hs : ∀ B, cross (S 0) B → rp (Y 0) B ≤ 1 :=
    fun _ hb => (Complex.re_le_norm _).trans (hb.disk (physical _ _))
  simpa only [one_pow] using Phase.tensor_bound (traceFree 0) hs ht

abbrev leftCircuit := device (-(1/2)) 0
abbrev rightCircuit := device (1/2) 0

theorem parity :
    ∃ (a b : Arm (P 0)) (u : ℂ), u * conj u = 1 ∧
      0 < pairGap/4 ∧
      pairGap/4 ≤ |circuitAccept a b u 2 rightCircuit 1 -
                    circuitAccept a b u 2 leftCircuit 1| ∧
      pairGap/4 ≤ |parallelAccept a b u (M := 2) (by decide) rightCircuit 1 -
                    parallelAccept a b u (M := 2) (by decide) leftCircuit 1| := by
  obtain ⟨a,b,u,hu,h⟩ := uniform_quarter (M := 2) (input 0) (output 0) (by decide)
    (physical (-(1/2)) 0) (physical (1/2) 0)
  obtain ⟨hc,hx⟩ := device_spec (-(1/2)) 0 1
  obtain ⟨hd,hy⟩ := device_spec (1/2) 0 1
  exact ⟨a,b,u,hu,div_pos positive_gap (by norm_num),h _ _ _ _ hc hd hx hy⟩

theorem precise :
    499/250 ≤ pairInfo ∧
    pairInfo ≤ 10 * Reset.Precision.design (S 0) (state 0 0) (D 0) 2 := by
  have h := Reset.Precision.factor_ten (M := 2) (f := fun x => state x 0) (traceFree 0)
    (show (0:ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
    (fun x _ => physical x 0) (tangent 0) (by decide)
  dsimp only at h
  rw [lawValues_eq (S 0) 2 (physical 0 0).1 (tangent 0)] at h
  refine ⟨le_trans ?_ h.1,h.2⟩
  apply le_trans _ (le_max_left _ _)
  norm_num
  linarith only [unit_information]

theorem precision_readout :
    ∃ (r : Tester (P 0) (history (P 0))) (E : Bit → Mat Bit) (a b : Arm (P 0)) (u : ℂ),
      (∀ i, (E i).PosSemidef) ∧ (∑ i, E i) = 1 ∧ u * conj u = 1 ∧
      499/250 ≤ repeatedInformation 2 r E (fun x => device x 0) (fun _ => 1) 0 ∧
      bitInformation (fun x => circuitAccept a b u 2 (device x 0) 1) 0 =
      bitInformation (fun x => parallelAccept a b u (M := 2) (by decide) (device x 0) 1) 0 := by
  obtain ⟨r,E,a,b,u,j,hE,h1,hu,_,hr,hs,hp,_⟩ :=
    Reset.Precision.receiver_ten (M := 2) (c := fun x => device x 0)
      (z := fun _ => 1) (input 0) (output 0)
      (show (0:ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
      (fun x _ => (device_spec x 0 1).1) (device_tangent 0) (by decide)
  refine ⟨r,E,a,b,u,hE,h1,hu,?_,hs.trans hp.symm⟩
  rw [hr,(device_spec 0 0 1).2]
  norm_num
  linarith only [unit_information]

theorem hidden_label :
    0 < pairInfo ∧ pairInfo ≤ 2 * (4:ℝ) ∧
    pairInfo ≤ 2^2*jOne (S 0) (state 0 0) (D 0) /
      (1+(2-1)*jOne (S 0) (state 0 0) (D 0)/4) := by
  let p (_ : Bool) : ℝ := 1/2
  let d (b : Bool) : ℝ := if b then 1 else -1
  let z (b : Bool) := if b then Y 0 else X 0
  have hz (b : Bool) : proc (S 0) (z b) := by
    cases b
    · exact physical (-(1/2)) 0
    · exact physical (1/2) 0
  have hx : state 0 0 = ∑ b, p b • z b := by
    rw [atZero,Fintype.sum_bool]
    norm_num [p,z,X,Y,state,Set.mem_Ioo]
    module
  have hs : D 0 = ∑ b, d b • z b := by
    rw [Fintype.sum_bool]
    norm_num [d,z,X,Y,state,Set.mem_Ioo]
    module
  have h := Reset.Labels.mixture (traceFree 0) 2 p d z (by intro; norm_num [p])
    (by norm_num [p]) (by norm_num [d]) hz hx hs (K := 4)
    (by norm_num [p,d]) (by norm_num)
  refine ⟨lt_of_lt_of_le (by norm_num) precise.1,?_⟩
  simpa only [Nat.cast_ofNat] using h

#print axioms positive_gap
#print axioms coherence
#print axioms parity
#print axioms precise
#print axioms precision_readout
#print axioms hidden_label

end QuantumLearning.PaperWitness.Devices
