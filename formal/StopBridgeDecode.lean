import StopBridgeDriveDiff
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
namespace Encoding
variable (c : Encoding A Y d r)

def deliver (o : d) (z : b × e) (R : Mat d) (m : ℕ) (V : Mat n) (X : Mat a) :=
  omitEnv (channelMap (channelDecoder z c.readout R) (c.circuit o V X m))

structure Decoder where
  o : d
  z : b × e
  complement : Mat d
  complete : c.readoutᴴ*c.readout + complementᴴ*complement = 1

omit [Fintype a] [DecidableEq h] in
theorem has_destination [Nonempty a] {J : Matrix h a ℂ} (hj : Jᴴ*J = 1) : Nonempty h := by
  by_contra hx
  have _ : IsEmpty h := not_nonempty_iff.mp hx
  obtain ⟨x⟩ : Nonempty a := inferInstance
  have hh := Matrix.ext_iff.mpr hj x x
  simp [Matrix.mul_apply] at hh

omit [DecidableEq e] [DecidableEq b] [Fintype a] [DecidableEq n] in
theorem decoder_exists [Nonempty a] (hn : (Y none)ᴴ * Y none = 1) :
    Nonempty (Decoder c) := by
  obtain ⟨o⟩ := has_destination c.launch
  obtain ⟨z⟩ := has_destination hn
  obtain ⟨R,hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp c.defect.nonneg
  rw [star_eq_conjTranspose] at hr
  exact ⟨⟨o,z,R,by rw [← hr,add_sub_cancel]⟩⟩

theorem realized (hf : Sensor f A) (hm : 0 < m) (hn : Nᴴ*N = 1) (hy : Y none = N)
    (hd : ∀ i, D i = changeMap m (Y (some i)) N) (R : Decoder c) :
    ∃ (q : Type) (_ : Fintype q) (K : Matrix (b × q) (Slots m n × a) ℂ),
      Performs K f N D ∧
      ∀ V X, returned K V X = c.deliver R.o R.z R.complement m V X := by
  classical
  obtain ⟨w,hw,B,i,hb,hc,he⟩ := c.circuit_transfer hf.nominal_unitary R.o m
  let Z := channelDecoder R.z c.readout R.complement
  let L := fun v : w × Option d => Z v.2 * B v.1
  have hl : Normal L := hb.split (channelDecoder_complete R.z R.complete)
  have hs (V) : channelOutput (L (i,none)) V = c.success m V := by
    unfold L
    rw [output_post,he]
    rfl
  refine ⟨_,_,stack L,hl.performs (i:=(i,none)) hf hm hn ?_ ?_,?_⟩
  · rw [hs,c.success_nominal hf,hy]
  · intro u X
    simp only [returned,hs,hd,←hy]
    exact c.success_derivative hf _ _ _
  intro V X
  rw [stack_wires,deliver]
  unfold L
  rw [wires_split (B:=B),hc]

#print axioms decoder_exists
#print axioms realized
end Encoding
end Phase.Operations
