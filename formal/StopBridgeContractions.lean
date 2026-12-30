import StopBridgeReusable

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

variable {K : Matrix B (Slots m D × A) ℂ}

def probes (K : Matrix B (Slots m D × A) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => Mat D) (Matrix B A ℂ) where
  toFun X := Matrix.of fun b a => ∑ s, K b (s,a) * ∏ j, choiKet (X j) (s j)
  map_update_add' := by
    intro h X i P Q
    have hh := Subsingleton.elim h (instDecidableEqFin m)
    subst h
    ext b a
    simp only [Matrix.of_apply,Matrix.add_apply,echo_update_product]
    simp only [Matrix.add_apply,choiKet,add_mul,mul_add,
      Finset.sum_add_distrib]
  map_update_smul' := by
    intro h X i z P
    have hh := Subsingleton.elim h (instDecidableEqFin m)
    subst h
    ext b a
    simp only [Matrix.of_apply,Matrix.smul_apply,echo_update_product]
    simp only [Matrix.smul_apply,choiKet,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq D] [DecidableEq B] [Fintype B] [DecidableEq A] in
lemma probes_act (K : Matrix B (Slots m D × A) ℂ) (X : Fin m → Mat D) (x : Ket A) :
    act (probes K X) x = echoProduct (channelSlice K x) X := by
  ext b
  simp only [act,echoProduct,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,probes,
    MultilinearMap.coe_mk,channelSlice,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

omit [DecidableEq B] in
theorem q_contract (ht : ChannelTest K) (X : Fin m → Mat D) :
    ‖probes K X‖ ≤ ∏ j, ‖X j‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  intro x hx
  change ‖act (probes K X) x‖ ≤ _
  rw [probes_act]
  exact echoProduct_bound (ht x hx) X

omit [DecidableEq B] in
theorem probes_unitary (ht : ChannelTest K) {X : Fin m → Mat D}
    (h : ∀ j, (X j)ᴴ * X j = 1) :
    (probes K X)ᴴ * probes K X = 1 := by
  apply isometric_of_unit
  intro x hx
  rw [probes_act]
  have hn := (ht x hx).normalized _ (fun i => unitary_channel _ (h i))
  rw [Fintype.sum_unique] at hn
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [echoProduct_sq,rp,hn,Complex.one_re,one_pow]

def amplitude (ht : ChannelTest K) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m => Mat D) (Matrix B A ℂ) :=
  (probes K).mkContinuous 1 fun X => by rw [one_mul]; exact q_contract ht X

omit [DecidableEq B] [DecidableEq A] [Fintype B] [Fintype A] [DecidableEq D] in
theorem probes_constant (K : Matrix B (Slots m D × A) ℂ) (U : Mat D) :
    probes K (fun _ => U) = channelOutput K U := rfl

#print axioms q_contract
#print axioms probes_unitary
end Phase.Radius
