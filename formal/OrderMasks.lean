import OrderNormalize

/-!
# The twenty-seven independent coefficients
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls

set_option maxRecDepth 8000
set_option maxHeartbeats 3400000

theorem mask000 {F : CM} (h : Normal F) :
    F 0 0 + F 1 1 + F 2 2 + F 3 3 + F 4 4 + F 5 5 + F 6 6 + F 7 7 = 1 := by
  have w := cancel h 0 0 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask001 {F : CM} (h : Normal F) :
    F 0 1 + F 2 3 + F 4 5 + F 6 7 = 0 := by
  have w := cancel h 0 0 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask002 {F : CM} (h : Normal F) :
    F 1 0 + F 3 2 + F 5 4 + F 7 6 = 0 := by
  have w := cancel h 0 0 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask010 {F : CM} (h : Normal F) :
    F 0 2 + F 1 3 + F 4 6 + F 5 7 = 0 := by
  have w := cancel h 0 1 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask011 {F : CM} (h : Normal F) :
    F 0 3 + F 4 7 = 0 := by
  have w := cancel h 0 1 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask012 {F : CM} (h : Normal F) :
    F 1 2 + F 5 6 = 0 := by
  have w := cancel h 0 1 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask020 {F : CM} (h : Normal F) :
    F 2 0 + F 3 1 + F 6 4 + F 7 5 = 0 := by
  have w := cancel h 0 2 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask021 {F : CM} (h : Normal F) :
    F 2 1 + F 6 5 = 0 := by
  have w := cancel h 0 2 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask022 {F : CM} (h : Normal F) :
    F 3 0 + F 7 4 = 0 := by
  have w := cancel h 0 2 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask100 {F : CM} (h : Normal F) :
    F 0 4 + F 1 5 + F 2 6 + F 3 7 = 0 := by
  have w := cancel h 1 0 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask101 {F : CM} (h : Normal F) :
    F 0 5 + F 2 7 = 0 := by
  have w := cancel h 1 0 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask102 {F : CM} (h : Normal F) :
    F 1 4 + F 3 6 = 0 := by
  have w := cancel h 1 0 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask110 {F : CM} (h : Normal F) :
    F 0 6 + F 1 7 = 0 := by
  have w := cancel h 1 1 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask111 {F : CM} (h : Normal F) :
    F 0 7 = 0 := by
  have w := cancel h 1 1 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask112 {F : CM} (h : Normal F) :
    F 1 6 = 0 := by
  have w := cancel h 1 1 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask120 {F : CM} (h : Normal F) :
    F 2 4 + F 3 5 = 0 := by
  have w := cancel h 1 2 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask121 {F : CM} (h : Normal F) :
    F 2 5 = 0 := by
  have w := cancel h 1 2 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask122 {F : CM} (h : Normal F) :
    F 3 4 = 0 := by
  have w := cancel h 1 2 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask200 {F : CM} (h : Normal F) :
    F 4 0 + F 5 1 + F 6 2 + F 7 3 = 0 := by
  have w := cancel h 2 0 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask201 {F : CM} (h : Normal F) :
    F 4 1 + F 6 3 = 0 := by
  have w := cancel h 2 0 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask202 {F : CM} (h : Normal F) :
    F 5 0 + F 7 2 = 0 := by
  have w := cancel h 2 0 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask210 {F : CM} (h : Normal F) :
    F 4 2 + F 5 3 = 0 := by
  have w := cancel h 2 1 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask211 {F : CM} (h : Normal F) :
    F 4 3 = 0 := by
  have w := cancel h 2 1 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask212 {F : CM} (h : Normal F) :
    F 5 2 = 0 := by
  have w := cancel h 2 1 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask220 {F : CM} (h : Normal F) :
    F 6 0 + F 7 1 = 0 := by
  have w := cancel h 2 2 0
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask221 {F : CM} (h : Normal F) :
    F 6 1 = 0 := by
  have w := cancel h 2 2 1
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

theorem mask222 {F : CM} (h : Normal F) :
    F 7 0 = 0 := by
  have w := cancel h 2 2 2
  simpa [ev,Fin.sum_univ_eight,high,mid,low,pick,code,offset,add_assoc] using w

end Phase.ThreeCalls

#print axioms Phase.ThreeCalls.mask000
#print axioms Phase.ThreeCalls.mask001
#print axioms Phase.ThreeCalls.mask002
#print axioms Phase.ThreeCalls.mask010
#print axioms Phase.ThreeCalls.mask011
#print axioms Phase.ThreeCalls.mask012
#print axioms Phase.ThreeCalls.mask020
#print axioms Phase.ThreeCalls.mask021
#print axioms Phase.ThreeCalls.mask022
#print axioms Phase.ThreeCalls.mask100
#print axioms Phase.ThreeCalls.mask101
#print axioms Phase.ThreeCalls.mask102
#print axioms Phase.ThreeCalls.mask110
#print axioms Phase.ThreeCalls.mask111
#print axioms Phase.ThreeCalls.mask112
#print axioms Phase.ThreeCalls.mask120
#print axioms Phase.ThreeCalls.mask121
#print axioms Phase.ThreeCalls.mask122
#print axioms Phase.ThreeCalls.mask200
#print axioms Phase.ThreeCalls.mask201
#print axioms Phase.ThreeCalls.mask202
#print axioms Phase.ThreeCalls.mask210
#print axioms Phase.ThreeCalls.mask211
#print axioms Phase.ThreeCalls.mask212
#print axioms Phase.ThreeCalls.mask220
#print axioms Phase.ThreeCalls.mask221
#print axioms Phase.ThreeCalls.mask222

