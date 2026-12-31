import LeapsInBounds.Proofs.Ramsey79.N.Masks

/-!
# Ramsey79.N.Chunks01 — Kernel Checks of 2 Chunks (about 17676 search steps)
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace LeapsInBounds.Proofs.Ramsey79.N

open LeapsInBounds.Proofs.Ramsey513

theorem cR_56 : checkPeelChunk4 rowR4 rowB4 7 lR_56 mR_74 = true :=
  by decide +kernel

theorem cR_57 : checkPeelChunk4 rowR4 rowB4 7 lR_57 mR_75 = true :=
  by decide +kernel

end LeapsInBounds.Proofs.Ramsey79.N
