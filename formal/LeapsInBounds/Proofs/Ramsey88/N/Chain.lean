import LeapsInBounds.Proofs.Ramsey88.N.Chunks00

/-!
# Ramsey88.N.Chain — Joining the Chunks: No Independent Set of Size 7 Among the Non-neighbors of `0`
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace LeapsInBounds.Proofs.Ramsey88.N

open LeapsInBounds.Proofs.Ramsey513

theorem smR_14 : NoCliqueM4 rowR4 7 mR_14 := tlR
theorem smR_13 : NoCliqueM4 rowR4 7 mR_13 := chR cR_13 smR_14
theorem smR_12 : NoCliqueM4 rowR4 7 mR_12 := chR cR_12 smR_13
theorem smR_11 : NoCliqueM4 rowR4 7 mR_11 := chR cR_11 smR_12
theorem smR_10 : NoCliqueM4 rowR4 7 mR_10 := chR cR_10 smR_11
theorem smR_9 : NoCliqueM4 rowR4 7 mR_9 := chR cR_9 smR_10
theorem smR_8 : NoCliqueM4 rowR4 7 mR_8 := chR cR_8 smR_9
theorem smR_7 : NoCliqueM4 rowR4 7 mR_7 := chR cR_7 smR_8
theorem smR_6 : NoCliqueM4 rowR4 7 mR_6 := chR cR_6 smR_7
theorem smR_5 : NoCliqueM4 rowR4 7 mR_5 := chR cR_5 smR_6
theorem smR_4 : NoCliqueM4 rowR4 7 mR_4 := chR cR_4 smR_5
theorem smR_3 : NoCliqueM4 rowR4 7 mR_3 := chR cR_3 smR_4
theorem smR_2 : NoCliqueM4 rowR4 7 mR_2 := chR cR_2 smR_3
theorem smR_1 : NoCliqueM4 rowR4 7 mR_1 := chR cR_1 smR_2
theorem smR_0 : NoCliqueM4 rowR4 7 mR_0 := chR cR_0 smR_1
theorem noCliqueR : NoCliqueM4 rowR4 7 full := smR_0

end LeapsInBounds.Proofs.Ramsey88.N
