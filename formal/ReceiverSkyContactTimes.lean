import DustUniformHistory

/-!
# Measurability when contact is counted at any time in the exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000

open MeasureTheory
open QuantumLearning.Receiver.Grain.Uniform

variable (p : Uniform.Run)

lemma along_plane (z : ℂ) {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    p.track z t = z.re • p.track 1 t + z.im • p.track Complex.I t := by
  have hplus (a b : ℂ) : p.track (a+b) t = p.track a t + p.track b t := by
    have he := p.agrees (z:=a+b) (p.add_motion a b)
      (by simp only [Pi.add_apply,(p.motion a).2.1,(p.motion b).2.1])
      (by simp only [Pi.add_apply,(p.motion a).2.2,(p.motion b).2.2,add_zero])
    exact (he ht).symm
  have hscale (c : ℝ) (a : ℂ) : p.track (c • a) t = c • p.track a t := by
    have he := p.agrees (z:=c • a) (p.scale_motion c a)
      (by simp only [Pi.smul_apply,(p.motion a).2.1])
      (by simp only [Pi.smul_apply,(p.motion a).2.2,smul_zero])
    exact (he ht).symm
  have he : z.re • (1:ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  exact (congrArg (fun u => p.track u t) he).symm.trans
    ((hplus _ _).trans (congrArg₂ (· + ·) (hscale _ _) (hscale _ _)))

lemma continuous_track :
    Continuous (fun x : ℂ × Icc (0:ℝ) p.T => p.track x.1 x.2) := by
  have hc (z : ℂ) : Continuous (fun x : ℂ × Icc (0:ℝ) p.T => p.track z x.2) :=
    (path_continuous (p.motion z).1).domRestrict.comp continuous_snd
  have g := ((Complex.continuous_re.comp continuous_fst).smul (hc 1)).add
    ((Complex.continuous_im.comp continuous_fst).smul (hc Complex.I))
  exact g.congr fun x => (along_plane p x.1 x.2.property).symm

/-- Includes the release time. The trajectory is followed without an intervening collision. -/
def anyContact (r : ℝ) :=
  {z : ℂ | z ∈ impact r ∧ ∃ t ∈ Icc 0 p.T, ‖p.track z t‖ ≤ r}

theorem anyContact_compact (r : ℝ) : IsCompact (anyContact p r) := by
  let T := Icc (0:ℝ) p.T
  let S := {x : ℂ × T | ‖p.track x.1 x.2‖ ≤ r}
  have hc : IsClosed S := isClosed_le (continuous_track p).norm continuous_const
  have hd : IsCompact (impact r) := isCompact_closedBall _ _
  have he : anyContact p r = Prod.fst '' ((impact r ×ˢ (univ : Set T)) ∩ S) := by
    ext z
    constructor
    · rintro ⟨hz,t,ht,hr⟩
      exact ⟨(z,⟨t,ht⟩),⟨⟨hz,mem_univ _⟩,hr⟩,rfl⟩
    rintro ⟨⟨x,t⟩,⟨⟨hx,_⟩,hr⟩,rfl⟩
    exact ⟨hx,t.val,t.property,hr⟩
  rw [he]
  exact ((hd.prod isCompact_univ).inter_right hc).image continuous_fst

end QuantumLearning.Receiver.Decision.Sky

#print axioms QuantumLearning.Receiver.Decision.Sky.along_plane
#print axioms QuantumLearning.Receiver.Decision.Sky.continuous_track
#print axioms QuantumLearning.Receiver.Decision.Sky.anyContact_compact
