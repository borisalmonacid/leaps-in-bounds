import LeapsInBounds.Proofs.Ramsey88.E.Chunks00

/-!
# Ramsey88.E.Chain — Joining the Chunks: No `K_7` Among the Neighbors of `0`
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace LeapsInBounds.Proofs.Ramsey88.E

open LeapsInBounds.Proofs.Ramsey513

theorem smB_13 : NoCliqueM4 rowB4 7 mB_13 := tlB
theorem smB_12 : NoCliqueM4 rowB4 7 mB_12 := chB cB_12 smB_13
theorem smB_11 : NoCliqueM4 rowB4 7 mB_11 := chB cB_11 smB_12
theorem smB_10 : NoCliqueM4 rowB4 7 mB_10 := chB cB_10 smB_11
theorem smB_9 : NoCliqueM4 rowB4 7 mB_9 := chB cB_9 smB_10
theorem smB_8 : NoCliqueM4 rowB4 7 mB_8 := chB cB_8 smB_9
theorem smB_7 : NoCliqueM4 rowB4 7 mB_7 := chB cB_7 smB_8
theorem smB_6 : NoCliqueM4 rowB4 7 mB_6 := chB cB_6 smB_7
theorem smB_5 : NoCliqueM4 rowB4 7 mB_5 := chB cB_5 smB_6
theorem smB_4 : NoCliqueM4 rowB4 7 mB_4 := chB cB_4 smB_5
theorem smB_3 : NoCliqueM4 rowB4 7 mB_3 := chB cB_3 smB_4
theorem smB_2 : NoCliqueM4 rowB4 7 mB_2 := chB cB_2 smB_3
theorem smB_1 : NoCliqueM4 rowB4 7 mB_1 := chB cB_1 smB_2
theorem smB_0 : NoCliqueM4 rowB4 7 mB_0 := chB cB_0 smB_1
theorem noCliqueB : NoCliqueM4 rowB4 7 full := smB_0

end LeapsInBounds.Proofs.Ramsey88.E
