import StopBridgeThreshold
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}


variable {a : Counter p} {k j l : ℕ} {ks : List ℕ}

def Flat (a : Counter p) (k : ℕ) : Prop :=
  ∀ i, a.x i = if i.val < k then a.info/k else 0

def Ready (a : Counter p) (k : ℕ) : Prop :=
  0 < k → (∑ i, a.x i) = a.info ∧ ∀ i j : Fin p, j.val < k → a.x i ≤ a.x j

theorem initial_flat (p k : ℕ) : Flat (Counter.initial p) k := by
  intro i
  simp [Counter.initial]

theorem Flat.ready (ha : Flat a k) (hk : k ≤ p) : Ready a k := by
  intro h
  constructor
  · unfold Flat at ha
    simp only [ha,front_sum,min_eq_right hk,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  intro i j hj
  rw [ha,ha,ite_eq_left hj]
  split
  · exact le_rfl
  exact div_nonneg a.nonneg (by positivity)

theorem Ready.down (ha : Ready a k) (hl : l ≤ k) : Ready a l :=
  fun h => ⟨(ha (h.trans_le hl)).1,fun i j hj =>
    (ha (h.trans_le hl)).2 i j (hj.trans_le hl)⟩

theorem Ready.higher (ha : Ready a k) (hk : 0 < k) :
    ∀ i j : Fin p, j.val < k → boost a.x i ≤ boost a.x j := by
  intro i j hj
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (root_nonneg _ _))
    (add_le_add_right (Real.sqrt_le_sqrt ((ha hk).2 i j hj)) _) _

theorem Ready.span (ha : Ready a k) : Ready (a.step p) k := by
  intro h
  rw [Counter.keeps_full _ le_rfl,boost_total a.sorted.nonneg,(ha h).1]
  exact ⟨rfl,ha.higher h⟩

theorem Ready.max_le (ha : Ready a k) (hk : k ≤ p) (ih : Fin p) :
    (k:ℝ) * boost a.x ih ≤ ∑ i, boost a.x i := by
  rw [← min_eq_right hk,← front_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · next hj => exact ha.higher (by omega) _ _ hj
  exact (boost_pos _ _).le

theorem Ready.compress (ha : Ready a (min p k)) : Flat (a.step k) (min p k) := by
  intro i
  change a.next k i = _
  unfold Counter.next
  split
  · next h =>
      let c := a.cutoff k h
      have hz : c.index = 0 := by
        by_contra hn
        let j : Fin p := ⟨0,by omega⟩
        have hd := c.first j (show 0 < c.index by omega)
        have hu := ha.max_le (min_le_left _ _) j
        rw [mean,show j.val = 0 from rfl,tail_zero,Nat.sub_zero] at hd
        exact hd.not_ge ((le_div_iff₀' (by positivity)).mpr hu)
      change c.pool i = _
      rw [Cutoff.pool,hz,ite_eq_right (by omega),Cutoff.level,hz,mean,tail_zero,
        boost_total a.sorted.nonneg,(ha h).1,Nat.sub_zero,Counter.step_info]
  next h =>
    have hz : min p k = 0 := by omega
    simp [hz]

theorem Flat.root_sum (ha : Flat a k) (hk : k ≤ p) :
    ∑ i, root a.x i = Real.sqrt ((k:ℝ)*a.info) := by
  have he (i : Fin p) : root a.x i = if i.val < k then Real.sqrt (a.info/k) else 0 := by
    rw [root,ha]
    split <;> simp
  simp only [he,front_sum,min_eq_right hk]
  rcases Nat.eq_zero_or_pos k with rfl|h
  · simp
  have hh := a.nonneg
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

#print axioms Ready.span
#print axioms Ready.compress
#print axioms Flat.root_sum
end Phase.MemorySchedule
