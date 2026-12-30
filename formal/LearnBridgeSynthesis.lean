import LearnBridgePathCertificate

/-!
# Finite uniform realization of all bounded measurable isolation envelopes
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}
variable {u v δ ε : ℝ} {w : ℝ → ℝ}
open Set

theorem subdivide (a : ℝ) (j : Fin 3) (hδ : δ ≤ 1) (n : ℕ)
    (hl : l ≤ r) (hw : IntegrableOn w (Ico l r)) (hd : Dominates f w l r δ)
    (ht : r-l < (2:ℝ)^n * δ) :
    ∃ P : Path l r, Tracks a j f P (budget a δ l r w) := by
  induction n generalizing l r with
  | zero =>
    rw [pow_zero, one_mul] at ht
    obtain ⟨x,hx,he⟩ := hd l r le_rfl hl le_rfl ht
    exact ⟨_, Tracks.atom hl hx hw he ht.le hδ⟩
  | succ n ih =>
    let b := (l+r)/2
    have h₁ : l ≤ b := by unfold b; linarith
    have h₂ : b ≤ r := by unfold b; linarith
    rw [pow_succ] at ht
    obtain ⟨P,hP⟩ := ih h₁ (hw.mono_set (Ico_subset_Ico_right h₂))
      (fun x y hx hxy hy => hd x y hx hxy (hy.trans h₂)) (by unfold b; linarith)
    obtain ⟨S,hS⟩ := ih h₂ (hw.mono_set (Ico_subset_Ico_left h₁))
      (fun x y hx hxy hy => hd x y (h₁.trans hx) hxy hy) (by unfold b; linarith)
    rw [budget_split a δ h₁ h₂ hw]
    exact ⟨_, hP.append hS⟩

theorem synthesize (ha : 0 ≤ a) (j : Fin 3) (hf : Envelope f) (hl : l ≤ r) (hε : 0 < ε) :
    ∃ P : Path l r, Tracks a j f P ε := by
  have hc := cost_nonneg a
  have hlen := sub_nonneg.mpr hl
  let K := cost a * (r-l) + 2*a + 1
  have hK : 0 < K := by unfold K; positivity
  let η := ε / K
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨w,hi,hw,d,hd,hdom⟩ := smooth_domination hf hl hη
  let δ := min (min η d) 1
  have hδ : 0 < δ := lt_min (lt_min hη hd) zero_lt_one
  have hsmall : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hsub : δ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((r-l)/δ) one_lt_two
  obtain ⟨P,hP⟩ := subdivide a j (show δ ≤ 1 from min_le_right _ _) n hl hi
    (fun x y hx hxy hy h => hdom x y hx hxy hy (h.trans_le hsub)) ((div_lt_iff₀ hδ).mp hn)
  refine ⟨P, hP.weaken ?_⟩
  unfold budget
  calc
    _ ≤ cost a * η * (r-l) + 2*a * η := by gcongr
    _ ≤ K * η := by unfold K; linarith
    _ = ε := mul_div_cancel₀ _ hK.ne'

#print axioms synthesize

end QuantumLearning.Control.Spin
