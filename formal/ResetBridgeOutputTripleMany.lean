import ResetBridgeOutputTripleSingle
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Phase _root_.Phase.UnitaryMemory _root_.Phase.Operations
  _root_.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Phase.Metrology
open NormedSpace
variable {X Y : Mat Qubit} {u t v : ℝ} {z : ℂ}
open _root_.Phase.Certification
variable {P Q : Mat (Qubit × Qubit)}

theorem rescale_gap {c d r : ℝ} (hc : 1 ≤ c) (hd : min 1 r / 1944 ≤ d) :
    min 1 (c*r) / 19440 ≤ min 1 (c*d) / 10 := by
  have h : min 1 (c*r) ≤ c * min 1 r := by
    rw [mul_min_of_nonneg _ _ (by linarith only [hc] : 0 ≤ c),mul_one]
    exact le_min ((min_le_left _ _).trans hc) (min_le_right _ _)
  have hh := mul_le_mul_of_nonneg_left hd (by linarith only [hc] : 0 ≤ c)
  rw [div_le_div_iff₀ (by norm_num) (by norm_num),min_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 19440)]
  exact le_min (by linarith only [min_le_left (1:ℝ) (c*r)]) (by linarith only [h,hh])

theorem triple_state_many (hm : 2 ≤ m) (hd : 0 ≤ δ) (S : Simulator Qubit Unit Qubit) :
    ∃ t, triple m δ t ∧
      let V := turn echoPauliZ t
      Around 1 δ V ∧ ∀ k : ℕ, 0 < k →
      stateScale m k δ / 19440 ≤ traceNorm
        (copies k (source (S.install m 1 V)) - copies k (echoPlusOut (echoTwo m V))) / 2 := by
  obtain ⟨t,ht,he⟩ := triple_state hm hd S
  have hv := triple_ball hm hd ht
  refine ⟨t,ht,hv,fun k hk => ?_⟩
  have hs := (S.install_valid m (U := 1) (by simp) hv.1).state
  exact (rescale_gap (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ k from hk) :
    (1:ℝ) ≤ (k:ℝ))) he).trans (collective_distance hs.1 (echoPlusOut_psd _)
      hs.2 (echoPlusOut_trace (echoTwo_unitary m hv.1)) hk)

theorem triple_channel_many (hm : 2 ≤ m) (hd : 0 ≤ δ) (S : Simulator Qubit Qubit Qubit) :
    ∃ t, triple m δ t ∧
      let V := turn echoPauliZ t
      Around 1 δ V ∧ ∀ k : ℕ, 0 < k →
      channelScale m k δ / 19440 ≤ distance
        (many k (S.install m 1 V)) (many k (choiOp (echoTwo m V))) := by
  obtain ⟨t,ht,he⟩ := triple_channel hm hd S
  have hv := triple_ball hm hd ht
  refine ⟨t,ht,hv,fun k hk => ?_⟩
  have hs := (S.install_valid m (U := 1) (by simp) hv.1).channel
  exact (rescale_gap (by exact_mod_cast (show 1 ≤ k from hk) : (1:ℝ) ≤ (k:ℝ)) he).trans
    (channel_amplification hs (echoTwo_unitary m hv.1) k)

end QuantumLearning.Reset.Output

#print axioms QuantumLearning.Reset.Output.triple_state_many
#print axioms QuantumLearning.Reset.Output.triple_channel_many
