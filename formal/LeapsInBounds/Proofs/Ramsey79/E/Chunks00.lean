import LeapsInBounds.Proofs.Ramsey79.E.Masks

/-!
# Ramsey79.E.Chunks00 — Kernel Checks of 3 Chunks (about 40601 search steps)
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace LeapsInBounds.Proofs.Ramsey79.E

open LeapsInBounds.Proofs.Ramsey513

theorem cB_0 : checkPeelChunk4 rowB4 rowR4 5 lB_0 mB_0 = true :=
  by decide +kernel

theorem cB_1 : checkPeelChunk4 rowB4 rowR4 5 lB_1 mB_1 = true :=
  by decide +kernel

theorem cB_2 : checkPeelChunk4 rowB4 rowR4 5 lB_2 mB_2 = true :=
  by decide +kernel

end LeapsInBounds.Proofs.Ramsey79.E
