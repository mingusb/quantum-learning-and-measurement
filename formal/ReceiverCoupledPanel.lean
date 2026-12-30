import ReceiverCoupledFree

/-!
# Combining the three correlated errors of a panel
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def Minimum (w : Fit) (r : Row) (p : Panel) :=
  allowance r.floor ≤ p.a.length w ∧ allowance r.floor ≤ p.b.length w ∧
    allowance r.floor ≤ p.c.length w

structure Envelope (w : Fit) (r : Row) (bs : List Panel) : Prop where
  len : bs.length = r.n
  small : r.lower*reference ≤ blockSpeed w bs
  large : blockSpeed w bs ≤ r.upper*reference
  floor : ∀ p ∈ bs, Minimum w r p

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}

theorem charge_panel (hd : 0 ≤ δ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hl : r.left ≤ a)
    (hu : a ≤ r.right) (ht : Tag r δ c k) {p : Sample}
    (hp : Minimum w r p.old) (he : admissible (allowance δ) p) :
    c*speed w p ≤ c*panelSpeed w p.old + a*delta (directions w p.old) p +
      6*k*allowance δ := by
  have h (z : Point) (e : Fit) (hz : allowance r.floor ≤ z.length w)
      (hε : within (allowance δ) e) :=
    change_bound hd hc ha hl hu hz ht (distance_error w z hε).1 (distance_error w z hε).2
  have hx := h _ _ hp.1 he.1
  have hy := h _ _ hp.2.1 he.2.1
  have hz := h _ _ hp.2.2 he.2.2.1
  simp only [speed,panelSpeed,delta,directions]
  linarith only [hx,hy,hz]

theorem charge_block (hd : 0 ≤ δ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hl : r.left ≤ a)
    (hu : a ≤ r.right) (ht : Tag r δ c k)
    (hp : ∀ p ∈ old ps, Minimum w r p) (he : permitted (allowance δ) ps) :
    c*free w ps ≤ c*blockSpeed w (old ps) + a*drift w ps +
      (ps.length:ℝ)*6*k*allowance δ := by
  induction ps with
  | nil => simp [free,old,blockSpeed,drift]
  | cons p ps ih =>
    have hh := charge_panel hd hc ha hl hu ht (hp _ List.mem_cons_self) (he p List.mem_cons_self)
    have hv := ih (fun _ hh => hp _ (List.mem_cons_of_mem p.old hh)) (permitted_tail he)
    have hf : free w (p::ps) = speed w p + free w ps := rfl
    have hb : blockSpeed w (old (p::ps)) = panelSpeed w p.old + blockSpeed w (old ps) := rfl
    have hx : drift w (p::ps) = delta (directions w p.old) p + drift w ps := rfl
    rw [hf,hb,hx,List.length_cons,Nat.cast_add_one]
    linarith only [hh,hv]

end QuantumLearning.Receiver.Robust

#print axioms QuantumLearning.Receiver.Robust.charge_panel
#print axioms QuantumLearning.Receiver.Robust.charge_block

