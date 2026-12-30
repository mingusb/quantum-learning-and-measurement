import WordSpectralPacket

/-!
# The endpoint kernel on a short spectral arc
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace
set_option maxRecDepth 6000
set_option maxHeartbeats 970000

open Real

def left (b x : ℝ) := sin ((b+x)/2)
def right (b x : ℝ) := sin ((b-x)/2)

variable {b x y : ℝ}

lemma sin_left (hb : b ≤ π/2) (hx : |x| ≤ b) : 0 ≤ left b x :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_le.mp hx])
    (by linarith [abs_le.mp hx, pi_pos])

lemma sin_right (hb : b ≤ π/2) (hx : |x| ≤ b) : 0 ≤ right b x :=
  sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_le.mp hx])
    (by linarith [abs_le.mp hx, pi_pos])

lemma chord_ordered (hb : b ≤ π/2) (hx : |x| ≤ b) (hy : |y| ≤ b) (hxy : x ≤ y) :
    cos ((x+y)/2) - cos (b-|y-x|/2) =
      2 * min (left b x) (left b y) * min (right b x) (right b y) := by
  have hr : right b y ≤ right b x := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [abs_le.mp hy,pi_pos]) (by linarith [abs_le.mp hx]) (by linarith)
  have hl : left b x ≤ left b y := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [abs_le.mp hx,pi_pos]) (by linarith [abs_le.mp hy]) (by linarith)
  rw [min_eq_left hl,min_eq_right hr,abs_of_nonneg (sub_nonneg.mpr hxy),cos_sub_cos,
    show ((x+y)/2+(b-(y-x)/2))/2 = (b+x)/2 by ring,
    show ((x+y)/2-(b-(y-x)/2))/2 = -((b-y)/2) by ring, sin_neg,left,right]
  ring

theorem chord (hb : b ≤ π/2) (hx : |x| ≤ b) (hy : |y| ≤ b) :
    cos ((x+y)/2) - cos (b-|y-x|/2) =
      2 * min (left b x) (left b y) * min (right b x) (right b y) := by
  rcases le_total x y with h|h
  · exact chord_ordered hb hx hy h
  rw [add_comm x y,abs_sub_comm, min_comm (left b x),min_comm (right b x)]
  exact chord_ordered hb hy hx h

end QuantumLearning.WordSpectral

#print axioms QuantumLearning.WordSpectral.sin_left
#print axioms QuantumLearning.WordSpectral.sin_right
#print axioms QuantumLearning.WordSpectral.chord_ordered
#print axioms QuantumLearning.WordSpectral.chord

