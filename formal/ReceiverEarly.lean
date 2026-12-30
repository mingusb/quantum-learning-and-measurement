import ReceiverPerturb
import ReceiverMargins

/-!
# Information of any protected policy with a compulsory internal readout
-/

noncomputable section
namespace QuantumLearning.Receiver

theorem inflate_nonneg {k q t : ℝ} (hk : 0 < k) (hq : 0 ≤ q) :
    0 ≤ inflate k q t := by unfold inflate; positivity

theorem inflate_merge {k r q s : ℝ} (hk : 0 < k) (n m : ℕ) :
    inflate k (q-s) (n*r) + inflate k s (m*r) ≤ inflate k q (((n+m:ℕ):ℝ)*r) := by
  have h0 : 0 ≤ 2*(1+k)*(n:ℝ)*m*r^2 := by positivity
  rw [Nat.cast_add]
  unfold inflate
  linarith only [h0]

variable {limit M : ℕ} {ds v past future : List ℕ} {ps : List Panel}
  {f : Direction → ℝ → ℝ} {s k r : ℝ} {c : Point} {w : Fit}

theorem Protocol.shifted_bound (h : Protocol limit ps f s) (he : Endpoints ds v M)
    (hl : limit < ds.length) (hw : Window c.center r w) (hk : 0 < k)
    (hd : ds = past ++ future) (hr : Covers c ps future) :
    Certified (inflate k (funds v M M past future) (future.length * shift r))
      (f (probe w)) s := by
  induction h generalizing past future with
  | done _ a =>
    exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin h0 h1 _ _ il ir =>
    exact (il hd hr).mix (ir hd hr) (inflate_nonneg hk (he.funds_nonneg le_rfl hd)) h0 h1
  | @measure n m ps B hn hs f s _ ih =>
    obtain ⟨x,y,rfl,hx,hy⟩ := hr.divide
    have hlen : x.length = n := hx.length.symm.trans List.length_ofFn
    have hne : x ≠ [] := List.ne_nil_of_length_pos (hlen.symm ▸ hn)
    have hsplit : ds = past ++ x ++ y := by rw [List.append_assoc]; exact hd
    have hprice : PriceBound x (funds v M M past (x ++ y) - funds v M M (past ++ x) y) :=
      he.step le_rfl hsplit hne (by intro ha; rw [ha] at hlen; omega)
    have hb := B.block_shift hw hk hx hprice
    have ht := hb.follow (f := fun z => f z (probe w)) (s := s)
      (inflate_nonneg hk (he.funds_nonneg le_rfl hsplit)) (fun z => ih z hsplit hy)
    simp only [Instrument.zero] at ht
    apply ht.weaken
    rw [List.length_append,hlen]
    exact inflate_merge hk _ _

theorem cut_shift (h : HasCut f s) (hw : Window protectedFit.center protectedRadius w) :
    Certified splitPrice (f (probe w)) s := by
  have ht := h.shifted_bound budgets (by rw [distances_size]; decide)
    hw farK_pos (List.nil_append distances).symm protected_cover
  rw [distances_size,Nat.cast_ofNat] at ht
  exact ht

end QuantumLearning.Receiver

#print axioms QuantumLearning.Receiver.inflate_nonneg
#print axioms QuantumLearning.Receiver.inflate_merge
#print axioms QuantumLearning.Receiver.Protocol.shifted_bound
#print axioms QuantumLearning.Receiver.cut_shift

