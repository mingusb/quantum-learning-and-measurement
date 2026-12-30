import StopBridgeSuccess

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

def line (U V : Mat D) (t : ℝ) := U + t • (V - U)

lemma line_derivative (U V : Mat D) (t : ℝ) :
    HasDerivAt (line U V) (V - U) t := by
  have hh := ((hasDerivAt_id t).smul_const (V - U)).const_add U
  rw [one_smul] at hh
  exact hh

lemma line_norm {U V : Mat D} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖line U V t‖ ≤ 1 := by
  have he : line U V t = (1-t) • U + t • V := by
    rw [line,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0]
  nlinarith [echo_op_unitary hu,echo_op_unitary hv]

variable {K : Matrix B (Slots m D × A) ℂ} {U V : Mat D}

def firstPulse (U V : Mat D) (i : Fin m) (t : ℝ) :=
  Function.update (fun _ : Fin m => line U V t) i (V-U)

def onePulse (K : Matrix B (Slots m D × A) ℂ) (U V : Mat D) (i : Fin m) (t : ℝ) :=
  probes K (firstPulse U V i t)

def twoPulses (K : Matrix B (Slots m D × A) ℂ) (U V : Mat D) (i j : Fin m) (t : ℝ) :=
  probes K (Function.update (firstPulse U V i t) j (V-U))

omit [DecidableEq B] in
lemma probes_derivative (ht : ChannelTest K) {X : ℝ → Fin m → Mat D} {Z : Fin m → Mat D}
    {t : ℝ} (h : HasDerivAt X Z t) :
    HasDerivAt (fun s => probes K (X s))
      (∑ i, probes K (Function.update (X t) i (Z i))) t := by
  have h' := (((amplitude ht).hasFDerivAt _).restrictScalars ℝ).comp_hasDerivAt t h
  change HasDerivAt _ (((amplitude ht).linearDeriv (X t)) Z) _ at h'
  rw [ContinuousMultilinearMap.linearDeriv_apply] at h'
  exact h'

omit [DecidableEq B] in
theorem line_output (ht : ChannelTest K) (U V : Mat D) (t : ℝ) :
    HasDerivAt (fun s => channelOutput K (line U V s)) (∑ i, onePulse K U V i t) t :=
  probes_derivative ht (X:=fun s _ => line U V s) (Z:=fun _ => V-U)
    (hasDerivAt_pi.mpr fun _ => line_derivative _ _ _)

omit [DecidableEq B] in
theorem pulse_derivative (ht : ChannelTest K) (U V : Mat D) (i : Fin m) (t : ℝ) :
    HasDerivAt (onePulse K U V i)
      (∑ j ∈ univ.erase i, twoPulses K U V i j t) t := by
  let Z := Function.update (fun _ : Fin m => V-U) i 0
  have h : HasDerivAt (firstPulse U V i) Z t := by
    rw [hasDerivAt_pi]
    intro j
    by_cases he : j = i
    · subst j
      simp only [Z,firstPulse,Function.update_self]
      exact hasDerivAt_const _ _
    · simp only [Z,firstPulse,Function.update_of_ne he]
      exact line_derivative _ _ _
  have hp := probes_derivative ht h
  have hz : probes K (Function.update (firstPulse U V i t) i (Z i)) = 0 :=
    (probes K).map_coord_zero i (by simp [Z])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hz,zero_add] at hp
  have he : (∑ j ∈ univ.erase i, probes K (Function.update (firstPulse U V i t) j (Z j))) =
      ∑ j ∈ univ.erase i, twoPulses K U V i j t :=
    Finset.sum_congr rfl fun j hj => by
      rw [show Z j = V-U from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
      rfl
  rw [he] at hp
  exact hp

#print axioms line_output
#print axioms pulse_derivative
end Phase.Radius
