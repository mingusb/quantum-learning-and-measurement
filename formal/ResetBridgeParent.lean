import ResetBridgePanelsL
import ResetBridgePanelsH
import ResetBridgePanelsC

/-!
# Propagating the seventh-block bounds back to the second block
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


def markerK : Q := factor [1,2]
def reduced : Q := markerK-(1-(spin 1).cos)*⟨1,2,by decide⟩
def stopFactor := factor [4,5]*reduced
def goFactor := factor [1,4,1,2]
def slope := eightPlaces 29003060
def limit := eightPlaces 87289950
def firstPlane : Cost := ⟨limit+slope*(spin 23).cos,slope,0⟩

def onStop := Tree.series pulse [4,5] (marker pulse rowL.tree rowH.tree)
def onGo := Tree.series pulse [1,4,1,2] rowC.tree
def parent : Window := ⟨pulse,1,4,by decide,by decide⟩
def second := parent.tree onStop onGo
def exam := Tree.delay pulse 23 second

lemma markerK_val : markerK.val = pulse.k*pulse.ks 2 := by
  rw [markerK,factor_val (by simp)]
  simp [Tree.product,Angle.ks_one]

lemma reduced_val : reduced.val = mark pulse := by
  rw [reduced,Q.sub_val,Q.mul_val,Q.sub_val,Q.one,k_value (by decide),
    Angle.ks_one,markerK_val,mark,show (⟨1,2,by decide⟩ : Q).val = 1/2 by norm_num [Q.val]]
  ring

lemma reduced_pos : 0 ≤ mark pulse := by
  have h : (0:Q).le reduced = true := by decide +kernel
  rwa [Q.le_iff,Q.zero,reduced_val] at h

lemma twice_short : 2*pulse.θ ≤ Real.pi/2 := by
  simpa using (pulse_short (by decide : 2 ≤ 86)).le

theorem stop_plane (f : Cost) (hf : f ∈ stopped) :
    (f.pull stopFactor).val.Bound onStop := by
  have hb := (usable readyL (f := f) hf).1
  have h := marker_plane pulse_pos twice_short reduced_pos hb (boundL f hf) (boundH f hf)
  have he := h.series (mul_nonneg hb reduced_pos) pulse [4,5]
  rw [Face.pull_mul] at he
  rw [Cost.pull_val,stopFactor,Q.mul_val,reduced_val,factor_val (by simp)]
  exact he

theorem go_plane (f : Cost) (hf : f ∈ continued) :
    (f.pull goFactor).val.Bound onGo := by
  have hb := (usable readyC (f := f) hf).1
  rw [Cost.pull_val,goFactor,factor_val (by simp)]
  exact (boundC f hf).series hb pulse [1,4,1,2]

structure Card where
  i : ℕ
  j : ℕ
  hA : ℤ
  hB : ℤ
  hE : ℤ

def selectStop : ℕ → Cost
  | 0 => stop₁
  | _+1 => stop₂

def selectGo : ℕ → Cost
  | 0 => go₁
  | 1 => stop₁
  | _+2 => go₃

lemma selectStop_mem (n : ℕ) : selectStop n ∈ stopped := by
  cases n <;> simp [selectStop,stopped]

lemma selectGo_mem (n : ℕ) : selectGo n ∈ continued := by
  match n with
  | 0 | 1 | _+2 => simp [selectGo,continued]

def Card.decode (y : Card) : Trio :=
  ⟨(selectStop y.i).pull stopFactor,(selectGo y.j).pull goFactor,⟨fine y.hA,fine y.hB,fine y.hE⟩⟩

def testP : Job Card := ⟨1,4,[firstPlane],Card.decode,fun _ => true⟩

theorem fitsP : Fits testP parent onStop onGo :=
  ⟨rfl,rfl,rfl,by decide,fun y _ =>
    ⟨stop_plane _ (selectStop_mem y.i),go_plane _ (selectGo_mem y.j)⟩⟩

lemma readyP : testP.usable = true := by decide +kernel

def CoversP (a b : Q) := Span testP parent onStop onGo a b

theorem pieceP {a b : Q} (u v : Spot Card) (l : List (Spot Card))
    (he : testP.piece a b u v l = true) : CoversP a b := fitsP.piece readyP he

theorem CoversP.join {a b c : Q} (h : CoversP a b) (h' : CoversP b c) :
    CoversP a c := Span.join h h'

theorem CoversP.bound (h : CoversP 0 ⟨3,5,by decide⟩) :
    firstPlane.val.Bound second := Span.closed h readyP _ List.mem_cons_self

end Check
end Gap
end QuantumLearning.GatePair

#print axioms QuantumLearning.GatePair.Gap.Check.stop_plane
#print axioms QuantumLearning.GatePair.Gap.Check.go_plane
#print axioms QuantumLearning.GatePair.Gap.Check.fitsP
