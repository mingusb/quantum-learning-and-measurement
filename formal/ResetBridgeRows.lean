import ResetBridgePanels

/-!
# The three seventh-block subtrees of the six-order experiment
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


def eightPlaces (n : ℤ) : Q := ⟨n,100000000,by decide⟩
def fine (n : ℤ) : Q := ⟨n,1000000000000000000,by decide⟩

def stop₁ : Cost := ⟨eightPlaces 115588050,eightPlaces 29068036,0⟩
def stop₂ : Cost := ⟨eightPlaces 115860076,eightPlaces 29335626,eightPlaces 60000⟩
def go₁ : Cost := ⟨eightPlaces 115305676,eightPlaces 28777356,0⟩
def go₃ : Cost := ⟨eightPlaces 116444291,eightPlaces 29940077,0⟩

def stopped := [stop₁,stop₂]
def continued := [go₁,stop₁,go₃]

structure Row where
  w : Window
  l : List ℕ
  r : List ℕ
  planes : List Cost

def rowL : Row := ⟨⟨pulse,65,21,by decide,by decide⟩,[9,38,86],[9,38,65],stopped⟩
def rowH : Row := ⟨⟨pulse,9,77,by decide,by decide⟩,[38,65,86],[9,38,65],stopped⟩
def rowC : Row := ⟨⟨pulse,38,27,by decide,by decide⟩,[9,65,86],[9,38,86],continued⟩

structure Ticket where
  fA : ℤ
  fB : ℤ
  gA : ℤ
  gB : ℤ
  hA : ℤ
  hB : ℤ
  hE : ℤ

def Ticket.decode (y : Ticket) : Trio :=
  ⟨⟨fine y.fA,fine y.fB,0⟩,⟨fine y.gA,fine y.gB,0⟩,⟨fine y.hA,fine y.hB,fine y.hE⟩⟩

namespace Row

def left (r : Row) := Tree.chain pulse r.l
def right (r : Row) := Tree.chain pulse r.r
def tree (r : Row) := r.w.tree r.left r.right

def task (r : Row) : Job Ticket :=
  ⟨r.w.J,r.w.B,r.planes,Ticket.decode,fun y =>
    y.decode.left.tangent r.l && y.decode.right.tangent r.r⟩

def Covers (r : Row) (a b : Q) := Span r.task r.w r.left r.right a b

theorem fits (r : Row) (he : r.w.γ = pulse) (hc : r.w.L ≤ 86)
    (hl : ∀ n ∈ r.l, n ≤ 86) (hr : ∀ n ∈ r.r, n ≤ 86) :
    Fits r.task r.w r.left r.right := by
  refine ⟨he,rfl,rfl,hc,?_⟩
  intro y hy
  change (y.decode.left.tangent r.l && y.decode.right.tangent r.r) = true at hy
  rw [Bool.and_eq_true,Cost.tangent_iff _ _ hl,Cost.tangent_iff _ _ hr] at hy
  exact ⟨hy.1.chain,hy.2.chain⟩

theorem piece {r : Row} (h : Fits r.task r.w r.left r.right) (hu : r.task.usable = true)
    {a b : Q} (u v : Spot Ticket) (l : List (Spot Ticket))
    (he : r.task.piece a b u v l = true) : r.Covers a b :=
  h.piece hu he

theorem Covers.join {r : Row} {a b c : Q} (h : r.Covers a b) (h' : r.Covers b c) :
    r.Covers a c := Span.join h h'

theorem Covers.bound {r : Row} (h : r.Covers 0 ⟨3,5,by decide⟩)
    (hu : r.task.usable = true) (f : Cost) (hf : f ∈ r.planes) :
    f.val.Bound r.tree := Span.closed h hu f hf

end Row

lemma fitsL : Fits rowL.task rowL.w rowL.left rowL.right :=
  rowL.fits rfl (by decide) (by simp [rowL]) (by simp [rowL])

lemma fitsH : Fits rowH.task rowH.w rowH.left rowH.right :=
  rowH.fits rfl (by decide) (by simp [rowH]) (by simp [rowH])

lemma fitsC : Fits rowC.task rowC.w rowC.left rowC.right :=
  rowC.fits rfl (by decide) (by simp [rowC]) (by simp [rowC])

lemma readyL : rowL.task.usable = true := by decide +kernel
lemma readyH : rowH.task.usable = true := by decide +kernel
lemma readyC : rowC.task.usable = true := by decide +kernel

end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.Row.fits
#print axioms QuantumLearning.GatePair.Gap.Check.Row.Covers.bound
