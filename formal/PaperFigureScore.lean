import PaperFigureWalk

/-!
# Exact nonnegative integer tallies for all 26 bins and the median and maximum cutoffs
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def stamp (t k : ℕ) : ℕ :=
  1+65536*((if 2815 ≤ t then 1 else 0) + 65536*((if 2825 ≤ t then 1 else 0) +
    65536*((if 4465 ≤ t then 1 else 0) + 65536*((if 4475 ≤ t then 1 else 0) +
    65536*(65536^k)))))

def placeN (u : ℕ) :=
  let d := (17*mesh)*(17*mesh)
  let t := 10000*u*u/d
  let k := (650*u*u + d)/(6*d)
  stamp t k

def addFirst (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addFirst f n + f n

def countCode (e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, g, u => placeN (progress u g + e)
  | s+1,g,u => addFirst (fun a => countCode e s (g-a) (progress u a)) (g+1)

lemma stamp_mono {t k t' k' : ℕ} (ht : t ≤ t') (hk : k ≤ k') :
    stamp t k ≤ stamp t' k' := by
  have hm (b : ℕ) : (if b ≤ t then 1 else 0 : ℕ) ≤ (if b ≤ t' then 1 else 0) := by
    split_ifs <;> omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 65536) hk
  have h1 := hm 2815
  have h2 := hm 2825
  have h3 := hm 4465
  have h4 := hm 4475
  unfold stamp
  omega

def indexR (x : ℝ) := ⌊(650*x+1)/6⌋₊
def testR (x : ℝ) := ⌊10000*x⌋₊
def stampR (x : ℝ) := stamp (testR x) (indexR x)

theorem stampR_mono : Monotone stampR := by
  intro a b hab
  exact stamp_mono (Nat.floor_mono (by linarith only [hab] : 10000*a ≤ 10000*b))
    (Nat.floor_mono (by linarith only [hab] : (650*a+1)/6 ≤ (650*b+1)/6))

end Phase.MemorySchedule.Timing.Figure

#print axioms Phase.MemorySchedule.Timing.Figure.stamp_mono
#print axioms Phase.MemorySchedule.Timing.Figure.stampR_mono
