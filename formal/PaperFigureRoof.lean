import PaperFigureScore

/-!
# Checking the upper endpoints over all 12,870 register schedules
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

set_option maxHeartbeats 30000000 in
theorem upper_tally : countCode 9 8 8 0 = 3753815692647188726999165159418735218831155669537585633847595386804878322894188710635664267577199125567873631673055097937960576736060361513868155499807683243241181944833890844747546179665839760902312534741071396027724637851791806685007328746595039322911302 := by
  decide +kernel

end Phase.MemorySchedule.Timing.Figure

#print axioms Phase.MemorySchedule.Timing.Figure.upper_tally
