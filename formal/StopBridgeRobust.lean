import StopBridgePathMass

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {budget : ℕ} {C : Mat n} {H : ι → Mat n} {e : ι ↪ Fin p}
  {K : Paths n a (a × n × n) ω m}

def localScore (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) (e : ι ↪ Fin p)
    (F : (Fin p → ℝ) → Mat (b × a)) : ℝ :=
  statistic P W (fun i => deriv (fun x : ℝ => F (Pi.single (e i) x)) 0)

omit [DecidableEq ω]
variable [Nonempty a]

theorem Suitable.target_test (hs : Suitable C H) (e : ι ↪ Fin p) (m : ℕ)
    (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] :
    evaluation (attach a C) (attach a C) (desired a m C e H 0) = 1 ∧
    localScore (attach a C) (directions a C H) e (desired a m C e H) =
      (m : ℝ) * Fintype.card ι := by
  constructor
  · simpa only [desired,sensor_zero,target_one] using (hs.quality a).agreement
  simp only [localScore,(desired_partial a C e H m _).deriv]
  exact (hs.quality a).target m

/-- Quantitative score bound without any assumption on the nominal channel. -/
theorem Suitable.robust [Nonempty ι] (hs : Suitable C H) (e : ι ↪ Fin p)
    (hk : Runs n (a × n × n) budget K) :
    let P := attach a C
    let W := directions a C H
    let F := experiment K e H
    let r := evaluation P P (F 0)
    let τ := deficit P W budget
    r ∈ Set.Icc (0 : ℝ) 1 ∧
    ((Fintype.card a * (Fintype.card ι + 1) - budget : ℕ) : ℝ) /
      (2 * Fintype.card a) ≤ τ ∧
    localScore P W e F ≤ (m : ℝ) * Fintype.card ι - 1/2 * ((m : ℝ)-1) * r * τ +
      m * Real.sqrt (2 * (1-r) * Fintype.card ι) := by
  have hq := hs.quality a
  dsimp only
  have hz : experiment K e H 0 = output (K (fun _ => 1)) := by rw [experiment,sensor_zero]
  rw [hz]
  refine ⟨?_,pack_deficit hq.nominal hq.center hq.products hq.stable budget,?_⟩
  · rw [eval_nominal]
    exact ⟨Score.mass_nonnegative _ _,Score.mass_bound hq.normalized.unit (normalized_paths hk)⟩
  simp only [localScore,(measured_partial hk e H _).deriv]
  exact path_bound hq hk (kick_balance hs.hermitian hs.balanced)

theorem Suitable.threshold [Nonempty ι] (hs : Suitable C H) (e : ι ↪ Fin p)
    (hk : Runs n (a × n × n) budget K) (hm : 2 ≤ m)
    (hr : 1 - evaluation (attach a C) (attach a C) (experiment K e H 0) ≤
      1 / (2048 * (Fintype.card a : ℝ)^2 * Fintype.card ι))
    (ht : (m : ℝ) * Fintype.card ι - m / (32 * (Fintype.card a : ℝ)) <
      localScore (attach a C) (directions a C H) e (experiment K e H)) :
    Fintype.card a * (Fintype.card ι+1) ≤ budget := by
  by_contra! h
  obtain ⟨_,hd,hv⟩ := hs.robust e hk
  have hp : (1:ℝ) ≤ ((Fintype.card a * (Fintype.card ι+1) - budget : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h
  have hτ := le_trans (div_le_div_of_nonneg_right hp (by positivity)) hd
  exact ht.not_ge (hv.trans (Score.strict_margin hm Fintype.card_pos Fintype.card_pos hr hτ))

#print axioms Suitable.target_test
#print axioms Suitable.robust
#print axioms Suitable.threshold
end Phase.EchoMemory.Probes
