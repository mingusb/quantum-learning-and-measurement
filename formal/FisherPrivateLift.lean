import FisherPrivateDual

/-!
# Exact coupling at a prescribed private overlap

A positive trace functional on the real space of two-block matrices
whose off-diagonal blocks are equal real multiples of the identity
extends to every matrix. Its diagonal blocks are prescribed by the two
private states. Its off-diagonal trace fixes the overlap.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology


variable {k : Type*} [Fintype k] [DecidableEq k]
variable {P Q A B C D : Mat k} {s d : ℝ}

def linkSpace (k : Type*) [DecidableEq k] : Submodule ℝ (Mat (k ⊕ k)) where
  carrier := {T | ∃ s : ℝ, T.toBlocks₁₂ = s • 1 ∧ T.toBlocks₂₁ = s • 1}
  zero_mem' := ⟨0, by change (0 : Mat k) = _; simp, by change (0 : Mat k) = _; simp⟩
  add_mem' := by
    rintro X Y ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    exact ⟨a+b, by change X.toBlocks₁₂ + Y.toBlocks₁₂ = _; rw [ha,hb,add_smul],
      by change X.toBlocks₂₁ + Y.toBlocks₂₁ = _; rw [ha',hb',add_smul]⟩
  smul_mem' := by
    rintro r X ⟨a,ha,ha'⟩
    exact ⟨r*a, by change r • X.toBlocks₁₂ = _; rw [ha,smul_smul],
      by change r • X.toBlocks₂₁ = _; rw [ha',smul_smul]⟩

omit [Fintype k] in
theorem link_iff : fromBlocks A B C D ∈ linkSpace k ↔
    ∃ s : ℝ, B = s • 1 ∧ C = s • 1 := Iff.rfl

omit [Fintype k] in
theorem link_adj {T : Mat (k ⊕ k)} (h : T ∈ linkSpace k) : Tᴴ ∈ linkSpace k := by
  obtain ⟨A,B,C,D,rfl⟩ := choose_blocks T
  obtain ⟨s,rfl,rfl⟩ := link_iff.mp h
  rw [fromBlocks_conjTranspose,conjTranspose_smul,star_trivial,conjTranspose_one]
  exact ⟨s,rfl,rfl⟩

def desiredLink (P Q : Mat k) (d : ℝ) :=
   fromBlocks P ((1-d/2) • P) ((1-d/2) • P) Q

theorem privateClose.link_pos (h : privateClose P Q d) {T : Mat (k ⊕ k)}
    (ht : T ∈ linkSpace k) (hp : T.PosSemidef) :
    0 ≤ rp (desiredLink P Q d) T := by
  obtain ⟨A,B,C,D,rfl⟩ := choose_blocks T
  obtain ⟨s,rfl,rfl⟩ := link_iff.mp ht
  have hb := h.dual_bound hp
  rw [desiredLink,rp_blocks,rp_smul,rp_one,trace_smul,show ((1-d/2) • P.trace).re = 1-d/2 by simp [h.2.2.1]]
  linarith only [hb]

theorem privateClose.lift (h : privateClose P Q d) :
    ∃ Z : Mat k, (fromBlocks P Z Zᴴ Q).PosSemidef ∧ Z.trace.re = 1-d/2 := by
  let T := desiredLink P Q d
  have ht : T.IsHermitian := by
    unfold T
    rw [IsHermitian,desiredLink,fromBlocks_conjTranspose,
      conjTranspose_smul,star_trivial,h.1.isHermitian.eq,h.2.1.isHermitian.eq]
  have hi : (1 : Mat (k ⊕ k)) ∈ linkSpace k := by
    rw [← fromBlocks_one,link_iff]
    exact ⟨0,by simp,by simp⟩
  have hf : ∀ X ∈ linkSpace k, (X + Xᴴ).PosSemidef → 0 ≤ pairMap T X := by
    intro X hx hp
    have hu := h.link_pos ((linkSpace k).add_mem hx (link_adj hx)) hp
    change 0 ≤ rp T (X + Xᴴ) at hu
    rw [rp_add,rp_conj ht] at hu
    change 0 ≤ rp T X
    linarith
  obtain ⟨R,hR,he⟩ := positive_trace_representation (linkSpace k) hi _ hf
  obtain ⟨A,Z,C,D,rfl⟩ := choose_blocks R
  have hC := psd_corner_adj hR
  subst C
  have hv (Y W : Mat k) (s : ℝ) : rp A Y + rp D W + 2*s*Z.trace.re =
      rp P Y + rp Q W + 2*s*(1-d/2) := by
    have hk := he (fromBlocks Y (s • 1) (s • 1) W) ⟨s,rfl,rfl⟩
    change rp _ _ = rp (desiredLink P Q d) _ at hk
    simp only [desiredLink,rp_blocks,rp_smul,rp_one,trace_conjTranspose,Complex.star_def,
      Complex.conj_re,trace_smul,show ((1-d/2) • P.trace).re = 1-d/2 by simp [h.2.2.1]] at hk
    linarith only [hk]
  have ha : A = P := rp_ext fun Y => by simpa using hv Y 0 0
  have hd : D = Q := rp_ext fun W => by simpa using hv 0 W 0
  subst A D
  exact ⟨Z,hR,by linarith only [hv 0 0 1]⟩

end Phase.Metrology

#print axioms Phase.Metrology.privateClose.lift

