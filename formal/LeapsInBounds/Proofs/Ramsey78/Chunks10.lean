import LeapsInBounds.Proofs.Ramsey78.Masks

/-!
# Ramsey78.Chunks10 — Kernel Checks of 6 Chunks (about 74559 search steps)
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace LeapsInBounds.Proofs.Ramsey78

open LeapsInBounds.Proofs.Ramsey513

theorem cR_306 : checkPeelChunk4 rowR4 rowB4 7 lR_306 mR_438 = true :=
  by decide +kernel

theorem cR_307 : checkPeelChunk4 rowR4 rowB4 7 lR_307 mR_439 = true :=
  by decide +kernel

theorem cR_308 : checkPeelChunk4 rowR4 rowB4 7 lR_308 mR_440 = true :=
  by decide +kernel

theorem cR_309 : checkPeelChunk4 rowR4 rowB4 7 lR_309 mR_441 = true :=
  by decide +kernel

theorem cR_310 : checkPeelChunk4 rowR4 rowB4 7 lR_310 mR_442 = true :=
  by decide +kernel

theorem cR_311 : checkPeelChunk4 rowR4 rowB4 7 lR_311 mR_443 = true :=
  by decide +kernel

end LeapsInBounds.Proofs.Ramsey78
