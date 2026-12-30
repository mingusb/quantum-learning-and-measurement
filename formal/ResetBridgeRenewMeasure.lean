import ResetBridgeRenewSupport
open Matrix _root_.Phase _root_.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {r : Mat A → ℝ}
  {depth : ι → ℕ} {H : ∀ i, Mat (Fin (depth i) → A)}
  {l : List ℕ} {ε : ℝ}
variable {β : ι → Type} [∀ i, Fintype (β i)]
  {G : ∀ i, β i → Mat Bool} {C : ∀ i, Operation (Fin (depth i) → A) Bool}
  {u : ∀ i, β i → Mat A → ℝ}

def readBlock (depth : ι → ℕ) (C : ∀ i, Operation (Fin (depth i) → A) Bool)
    (G : ∀ i, β i → Mat Bool) (z : Sigma β) :=
  (C z.1).pull (G z.1 z.2)

omit [Nonempty A] [DecidableEq A] [Fintype ι] [∀ i, Fintype (β i)] in
lemma readBlock_prob (i : ι) (j : β i) (X : ℕ → Mat A) :
    Dyadic.prob (depth := fun z : Sigma β => depth z.1) (readBlock depth C G) ⟨i,j⟩ X =
      rp (G i j) ((C i).push (Dyadic.tape (depth i) X)) :=
  congrArg Complex.re ((C i).pairing _ _)

omit [Nonempty A] in
lemma readBlock_valid (hc : Dyadic.Valid V depth C) (hg : ∀ i, POVM (G i)) :
    Dyadic.Readout V (fun z : Sigma β => depth z.1) (readBlock depth C G) := by
  refine ⟨fun z => (C z.1).pull_psd ((hg z.1).positive z.2),fun X hx => ?_⟩
  have he := congrArg Complex.re (hc X hx)
  rw [Complex.re_sum,Complex.one_re] at he
  rw [Fintype.sum_sigma]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  simp only [readBlock_prob]
  exact (hg i).read_total (fun _ => (C i).push (Dyadic.tape (depth i) X)) 0

def offered (depth : ι → ℕ) (C : ∀ i, Operation (Fin (depth i) → A) Bool)
    (G : ∀ i, β i → Mat Bool) (u : ∀ i, β i → Mat A → ℝ) (X : Mat A) :=
  ∑ i, ∑ j, rp (G i j) ((C i).push (copies (depth i) X)) * u i j X

omit [Nonempty A] in
theorem classic_offer (hc : Dyadic.Valid V depth C) (hg : ∀ i, POVM (G i))
    (hl : ∀ i, (Declared.after L (depth i)).Nonempty)
    (hu : ∀ i j, Classic V (Declared.after L (depth i)) (u i j)) :
    Classic V L (offered depth C G u) := by
  have he := Classic.step (r := fun z : Sigma β => u z.1 z.2) (readBlock_valid hc hg)
    (fun z => hl z.1) (fun z => hu z.1 z.2)
  convert he using 1
  funext X
  rw [offered,continueOn,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * u i j X) (readBlock_prob i j (fun _ => X) (C := C) (G := G)).symm

omit [Nonempty A] in
theorem offer_sign (hc : Dyadic.Valid V depth C) (hg : ∀ i, POVM (G i))
    (u : ∀ i, β i → Mat A → ℝ) (hx : proc V X) :
    2 * offered depth C G u X - 1 =
      ∑ i, ∑ j, rp (G i j) ((C i).push (copies (depth i) X)) * (2*u i j X - 1) := by
  let B := fun i j => rp (G i j) ((C i).push (copies (depth i) X))
  have ht : ∑ i, ∑ j, B i j = 1 := by
    have h := (readBlock_valid hc hg).normalized (fun _ => X) (fun _ => hx)
    rw [Fintype.sum_sigma] at h
    simp only [readBlock_prob] at h
    exact h
  unfold offered
  simp only [_root_.mul_sub,_root_.mul_one,Finset.sum_sub_distrib,← _root_.mul_assoc,
    mul_comm _ (2:ℝ)]
  simp only [_root_.mul_assoc,← Finset.mul_sum,show ∑ i, ∑ j, B i j = 1 from ht,B] at *

end QuantumLearning.Reset.Renewal

#print axioms QuantumLearning.Reset.Renewal.readBlock_valid
#print axioms QuantumLearning.Reset.Renewal.classic_offer
#print axioms QuantumLearning.Reset.Renewal.offer_sign
