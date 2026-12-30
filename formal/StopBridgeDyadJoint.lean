import StopBridgeDyadWindow
import ResetBridgeOptimalInfo
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}


variable {Γ : Type} [Fintype Γ]
  {H : Ω → Mat (Fin n → A)} {K : Γ → Mat (Fin m → A)}

def product (H : Ω → Mat (Fin n → A)) (K : Γ → Mat (Fin m → A))
    (z : Σ _ : Ω, Γ) := join (H z.1) (K z.2)

omit [Nonempty A] in
lemma product_normalized (hh : normalized V (∑ i, H i)) (hk : normalized V (∑ i, K i)) :
    normalized V (∑ z, product H K z) := by
  intro Y hy
  have h1 := hh (fun i => Y (Fin.castAdd m i)) (fun i => hy _)
  have h2 := hk (fun i => Y (Fin.natAdd n i)) (fun i => hy _)
  simp only [Matrix.sum_mul,trace_sum] at h1 h2
  rw [Matrix.sum_mul,trace_sum,Fintype.sum_sigma]
  simp only [product,join_pair,← Finset.mul_sum,h2,mul_one,h1]

omit [DecidableEq A] [Nonempty A] in
lemma join_rp {X : Mat A} (hx : X.PosSemidef) {U : Mat (Fin n → A)}
    {W : Mat (Fin m → A)} (hu : U.PosSemidef) (hw : W.PosSemidef) :
    rp (join U W) (copies (n+m) X) = rp U (copies n X) * rp W (copies m X) := by
  apply Complex.ofReal_injective
  rw [trace_real (join_psd hu hw).isHermitian (copies_psd _ hx).isHermitian,join_copies,
    Complex.ofReal_mul,trace_real hu.isHermitian (copies_psd _ hx).isHermitian,
    trace_real hw.isHermitian (copies_psd _ hx).isHermitian]

omit [Fintype Ω] [Fintype Γ] [Nonempty A] in
lemma product_outcomes (s : Surface V f D) (hh : ∀ i, (H i).PosSemidef)
    (hk : ∀ i, (K i).PosSemidef) :
    outcomes (product H K) f = independent (outcomes H f) (outcomes K f) := by
  funext z x
  exact join_rp (s.valid x).1 (hh _) (hk _)

lemma joint_lower (s : Surface V f D) (v : E)
    (hh : ∀ i, (H i).PosSemidef) (ht : normalized V (∑ i, H i))
    (hk : ∀ i, (K i).PosSemidef) (hs : normalized V (∑ i, K i)) :
    Metrology.fisher H (f 0) (D v) + Metrology.fisher K (f 0) (D v) ≤
      allInfo V f D v (n+m) := by
  have hb := s.outcome_bound (H:=product H K) (fun z => join_psd (hh z.1) (hk z.2))
    (product_normalized (H:=H) (K:=K) ht hs) v
  rwa [product_outcomes s hh hk,independent_info (s.outcome_law hh ht) (s.outcome_law hk hs),
    s.outcome_info hh,s.outcome_info hk] at hb

lemma J_nonneg (s : Surface V f D) (v : E) (n : ℕ) : 0 ≤ allInfo V f D v n := by
  obtain ⟨_,U,W,hu,hw⟩ := s.tangent_data v
  exact jAll_nonneg s.proper (s.valid 0) hu ⟨W,hw⟩ n

theorem superadditive (s : Surface V f D) (v : E) (n m : ℕ) :
    allInfo V f D v n + allInfo V f D v m ≤ allInfo V f D v (n+m) := by
  rw [← le_sub_iff_add_le]
  apply jAll_le s.proper
  intro k H hh ht
  rw [le_sub_iff_add_le,← le_sub_iff_add_le']
  apply jAll_le s.proper
  intro l K hk hs
  exact le_sub_iff_add_le'.mpr (joint_lower s v hh ht hk hs)

theorem increasing (s : Surface V f D) (v : E) : Monotone (allInfo V f D v) := by
  intro n m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (le_add_of_nonneg_right (J_nonneg s v k)).trans (superadditive s v n k)

#print axioms joint_lower
#print axioms superadditive
#print axioms increasing
end QuantumLearning.StopBridge.Dyadic
