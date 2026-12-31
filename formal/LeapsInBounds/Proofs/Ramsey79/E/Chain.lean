import LeapsInBounds.Proofs.Ramsey79.E.Chunks00

/-!
# Ramsey79.E.Chain — Joining the Chunks: No `K_6` Among the Neighbors of `0`
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace LeapsInBounds.Proofs.Ramsey79.E

open LeapsInBounds.Proofs.Ramsey513

theorem smB_3 : NoCliqueM4 rowB4 6 mB_3 := tlB
theorem smB_2 : NoCliqueM4 rowB4 6 mB_2 := chB cB_2 smB_3
theorem smB_1 : NoCliqueM4 rowB4 6 mB_1 := chB cB_1 smB_2
theorem smB_0 : NoCliqueM4 rowB4 6 mB_0 := chB cB_0 smB_1
theorem noCliqueB : NoCliqueM4 rowB4 6 full := smB_0

end LeapsInBounds.Proofs.Ramsey79.E
