import StopHullOptimal

/-!
# Exact rational computation for optimization over the reals

Only the certificate is transported across the field embedding. The
data, the algorithmic value, all endpoint probabilities and all tail
roots are rational. Competitors are arbitrary real laws.
-/

open Finset
noncomputable section
namespace QuantumLearning.StopHull
open StopTail

variable {n m : ℕ} {A B s : ℕ → ℚ} {x : ℚ} {r : Solution ℚ}

def embed (u : ℕ → ℚ) (j : ℕ) : ℝ := u j

def Solution.real (r : Solution ℚ) : Solution ℝ := ⟨r.value, embed r.mass, embed r.roots⟩

def Fit.real (f : Fit ℚ) : Fit ℝ := ⟨f.value, embed f.slope, f.vertex⟩

theorem width_embed (A : ℕ → ℚ) (i : ℕ) : width (embed A) i = ↑(width A i) := by
  simp [width,embed]

theorem price_embed (A s : ℕ → ℚ) (i : ℕ) :
    price (embed A) (embed s) i = ↑(price A s i) := by
  induction i with
  | zero => simp [price]
  | succ i ih => rw [price_succ,price_succ,ih,width_embed,Rat.cast_add,Rat.cast_mul]; rfl

theorem charge_embed (A s : ℕ → ℚ) (i : ℕ) :
    charge (embed A) (embed s) i = ↑(charge A s i) := by
  induction i with
  | zero => simp [charge]
  | succ i ih => rw [charge_succ,charge_succ,ih,width_embed,Rat.cast_add,Rat.cast_div]; rfl

theorem root_embed (s : ℕ → ℚ) (m i : ℕ) :
    root (embed s) m i = ↑(root s m i) := by
  by_cases h : i < m <;> simp [root,embed,h]

theorem Dual.real (h : Dual n A B x s) : Dual n (embed A) (embed B) (x : ℝ) (embed s) := by
  refine ⟨by simp [embed,h.origin], fun _ _ hij => Rat.cast_le.mpr (h.sorted hij),
    fun i => Rat.cast_pos.mpr (h.positive i), ?_, ?_⟩
  · rw [charge_embed,h.unit,Rat.cast_one]
  · intro j hj hn
    rw [price_embed,embed,← Rat.cast_add]
    exact Rat.cast_le.mpr (h.below j hj hn)

theorem Certificate.real (h : Certificate n A B x s m) :
    Certificate n (embed A) (embed B) (x : ℝ) (embed s) m := by
  refine ⟨h.toDual.real, fun _ _ hij => Rat.cast_le.mpr (h.ordered hij),
    h.active,h.last,by simp [embed,h.span],?_,?_⟩
  · rw [price_embed,embed,← Rat.cast_add,h.endpoint]
  · intro j hj hm ht
    rw [price_embed,embed,← Rat.cast_add,h.contact j hj hm (Rat.cast_lt.mp ht)]

theorem result_real (f : Fit ℚ) (m : ℕ) : (f.result m).real = f.real.result m := by
  have hr : embed (root f.slope m) = root (embed f.slope) m :=
    funext fun i => (root_embed f.slope m i).symm
  have he : embed (law f.slope m) = law (embed f.slope) m := by
    funext i
    rw [embed,law,law,root_embed,root_embed,Rat.cast_sub,Rat.cast_pow,Rat.cast_pow]
  simp only [Fit.result,Solution.real,Fit.real,hr,he]

theorem sure_real (B : ℕ → ℚ) (k : ℕ) : (sure B k).real = sure (embed B) k := by
  have he : embed (point k) = point k := by
    funext i
    by_cases hi : i+1 = k <;> simp [embed,point,hi]
  have hr : embed (fun i => if i < k then 1 else 0) = fun i => if i < k then 1 else 0 := by
    funext i
    by_cases hi : i < k <;> simp [embed,hi]
  simp only [Solution.real,sure,he,hr]
  rfl

theorem Verified.real (h : Verified n A B r) :
    Verified n (embed A) (embed B) r.real := by
  cases h with
  | @active m f hc =>
    rw [result_real]
    exact .active hc.real
  | alternative hk hn hd =>
    rw [sure_real]
    exact .alternative hk hn hd.real
  | empty hk hn hz hb =>
    rw [sure_real]
    exact .empty hk hn (fun i hi => by rw [width_embed,hz _ hi,Rat.cast_zero])
      (fun i hi hj => Rat.cast_le.mpr (hb i hi hj))

theorem rational_correct (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → ℚ) (hn : 0 < n) :
    Correct n (embed A) (embed B) (solve A B n).real :=
  (solve_verified h₀ ha B hn).real.correct

theorem rational_bellman (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → ℚ) (hn : 0 < n) :
    let r := solve A B n
    IsLaw n (embed r.mass) ∧
      (∀ i, √(tail n (embed r.mass) i) = (r.roots i : ℝ)) ∧
      objective n (embed A) (embed B) (embed r.mass) = (r.value : ℝ) ∧
      ∀ w, IsLaw n w → objective n (embed A) (embed B) w ≤ (r.value : ℝ) := by
  have h := rational_correct h₀ ha B hn
  exact ⟨h.feasible, h.square_roots, h.exact_value, h.upper⟩

#print axioms price_embed
#print axioms charge_embed
#print axioms Dual.real
#print axioms Certificate.real
#print axioms Verified.real
#print axioms rational_correct
#print axioms rational_bellman

end QuantumLearning.StopHull
