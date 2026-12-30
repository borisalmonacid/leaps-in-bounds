import LeapsInBounds.Proofs.DiskCoveringWeights22bPts

/-! Quadrant 3 of the check for `DiskCoveringWeights22b`: the squares of centers in this quadrant are split into
256 cells, each checked by the kernel. -/

namespace LeapsInBounds.Proofs.DiskCoveringWeights22b

open LeapsInBounds.Proofs.DiskCoveringWeights

theorem c_3_0_0_0_0 : chk 2500 (591 * 100000) 1000000 10 266240 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_0_1 : chk 2500 (591 * 100000) 1000000 10 266240 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_0_2 : chk 2500 (591 * 100000) 1000000 10 274432 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_0_3 : chk 2500 (591 * 100000) 1000000 10 274432 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_1_0 : chk 2500 (591 * 100000) 1000000 10 266240 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_1_1 : chk 2500 (591 * 100000) 1000000 10 266240 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_1_2 : chk 2500 (591 * 100000) 1000000 10 274432 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_1_3 : chk 2500 (591 * 100000) 1000000 10 274432 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_2_0 : chk 2500 (591 * 100000) 1000000 10 282624 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_2_1 : chk 2500 (591 * 100000) 1000000 10 282624 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_2_2 : chk 2500 (591 * 100000) 1000000 10 290816 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_2_3 : chk 2500 (591 * 100000) 1000000 10 290816 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_3_0 : chk 2500 (591 * 100000) 1000000 10 282624 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_3_1 : chk 2500 (591 * 100000) 1000000 10 282624 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_3_2 : chk 2500 (591 * 100000) 1000000 10 290816 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_0_3_3 : chk 2500 (591 * 100000) 1000000 10 290816 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_0_0 : chk 2500 (591 * 100000) 1000000 10 266240 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_0_1 : chk 2500 (591 * 100000) 1000000 10 266240 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_0_2 : chk 2500 (591 * 100000) 1000000 10 274432 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_0_3 : chk 2500 (591 * 100000) 1000000 10 274432 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_1_0 : chk 2500 (591 * 100000) 1000000 10 266240 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_1_1 : chk 2500 (591 * 100000) 1000000 10 266240 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_1_2 : chk 2500 (591 * 100000) 1000000 10 274432 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_1_3 : chk 2500 (591 * 100000) 1000000 10 274432 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_2_0 : chk 2500 (591 * 100000) 1000000 10 282624 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_2_1 : chk 2500 (591 * 100000) 1000000 10 282624 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_2_2 : chk 2500 (591 * 100000) 1000000 10 290816 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_2_3 : chk 2500 (591 * 100000) 1000000 10 290816 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_3_0 : chk 2500 (591 * 100000) 1000000 10 282624 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_3_1 : chk 2500 (591 * 100000) 1000000 10 282624 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_3_2 : chk 2500 (591 * 100000) 1000000 10 290816 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_1_3_3 : chk 2500 (591 * 100000) 1000000 10 290816 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_0_0 : chk 2500 (591 * 100000) 1000000 10 299008 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_0_1 : chk 2500 (591 * 100000) 1000000 10 299008 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_0_2 : chk 2500 (591 * 100000) 1000000 10 307200 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_0_3 : chk 2500 (591 * 100000) 1000000 10 307200 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_1_0 : chk 2500 (591 * 100000) 1000000 10 299008 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_1_1 : chk 2500 (591 * 100000) 1000000 10 299008 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_1_2 : chk 2500 (591 * 100000) 1000000 10 307200 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_1_3 : chk 2500 (591 * 100000) 1000000 10 307200 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_2_0 : chk 2500 (591 * 100000) 1000000 10 315392 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_2_1 : chk 2500 (591 * 100000) 1000000 10 315392 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_2_2 : chk 2500 (591 * 100000) 1000000 10 323584 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_2_3 : chk 2500 (591 * 100000) 1000000 10 323584 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_3_0 : chk 2500 (591 * 100000) 1000000 10 315392 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_3_1 : chk 2500 (591 * 100000) 1000000 10 315392 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_3_2 : chk 2500 (591 * 100000) 1000000 10 323584 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_2_3_3 : chk 2500 (591 * 100000) 1000000 10 323584 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_0_0 : chk 2500 (591 * 100000) 1000000 10 299008 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_0_1 : chk 2500 (591 * 100000) 1000000 10 299008 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_0_2 : chk 2500 (591 * 100000) 1000000 10 307200 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_0_3 : chk 2500 (591 * 100000) 1000000 10 307200 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_1_0 : chk 2500 (591 * 100000) 1000000 10 299008 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_1_1 : chk 2500 (591 * 100000) 1000000 10 299008 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_1_2 : chk 2500 (591 * 100000) 1000000 10 307200 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_1_3 : chk 2500 (591 * 100000) 1000000 10 307200 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_2_0 : chk 2500 (591 * 100000) 1000000 10 315392 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_2_1 : chk 2500 (591 * 100000) 1000000 10 315392 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_2_2 : chk 2500 (591 * 100000) 1000000 10 323584 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_2_3 : chk 2500 (591 * 100000) 1000000 10 323584 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_3_0 : chk 2500 (591 * 100000) 1000000 10 315392 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_3_1 : chk 2500 (591 * 100000) 1000000 10 315392 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_3_2 : chk 2500 (591 * 100000) 1000000 10 323584 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_0_3_3_3 : chk 2500 (591 * 100000) 1000000 10 323584 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_0_0 : chk 2500 (591 * 100000) 1000000 10 266240 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_0_1 : chk 2500 (591 * 100000) 1000000 10 266240 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_0_2 : chk 2500 (591 * 100000) 1000000 10 274432 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_0_3 : chk 2500 (591 * 100000) 1000000 10 274432 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_1_0 : chk 2500 (591 * 100000) 1000000 10 266240 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_1_1 : chk 2500 (591 * 100000) 1000000 10 266240 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_1_2 : chk 2500 (591 * 100000) 1000000 10 274432 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_1_3 : chk 2500 (591 * 100000) 1000000 10 274432 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_2_0 : chk 2500 (591 * 100000) 1000000 10 282624 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_2_1 : chk 2500 (591 * 100000) 1000000 10 282624 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_2_2 : chk 2500 (591 * 100000) 1000000 10 290816 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_2_3 : chk 2500 (591 * 100000) 1000000 10 290816 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_3_0 : chk 2500 (591 * 100000) 1000000 10 282624 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_3_1 : chk 2500 (591 * 100000) 1000000 10 282624 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_3_2 : chk 2500 (591 * 100000) 1000000 10 290816 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_0_3_3 : chk 2500 (591 * 100000) 1000000 10 290816 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_0_0 : chk 2500 (591 * 100000) 1000000 10 266240 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_0_1 : chk 2500 (591 * 100000) 1000000 10 266240 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_0_2 : chk 2500 (591 * 100000) 1000000 10 274432 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_0_3 : chk 2500 (591 * 100000) 1000000 10 274432 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_1_0 : chk 2500 (591 * 100000) 1000000 10 266240 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_1_1 : chk 2500 (591 * 100000) 1000000 10 266240 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_1_2 : chk 2500 (591 * 100000) 1000000 10 274432 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_1_3 : chk 2500 (591 * 100000) 1000000 10 274432 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_2_0 : chk 2500 (591 * 100000) 1000000 10 282624 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_2_1 : chk 2500 (591 * 100000) 1000000 10 282624 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_2_2 : chk 2500 (591 * 100000) 1000000 10 290816 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_2_3 : chk 2500 (591 * 100000) 1000000 10 290816 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_3_0 : chk 2500 (591 * 100000) 1000000 10 282624 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_3_1 : chk 2500 (591 * 100000) 1000000 10 282624 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_3_2 : chk 2500 (591 * 100000) 1000000 10 290816 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_1_3_3 : chk 2500 (591 * 100000) 1000000 10 290816 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_0_0 : chk 2500 (591 * 100000) 1000000 10 299008 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_0_1 : chk 2500 (591 * 100000) 1000000 10 299008 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_0_2 : chk 2500 (591 * 100000) 1000000 10 307200 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_0_3 : chk 2500 (591 * 100000) 1000000 10 307200 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_1_0 : chk 2500 (591 * 100000) 1000000 10 299008 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_1_1 : chk 2500 (591 * 100000) 1000000 10 299008 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_1_2 : chk 2500 (591 * 100000) 1000000 10 307200 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_1_3 : chk 2500 (591 * 100000) 1000000 10 307200 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_2_0 : chk 2500 (591 * 100000) 1000000 10 315392 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_2_1 : chk 2500 (591 * 100000) 1000000 10 315392 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_2_2 : chk 2500 (591 * 100000) 1000000 10 323584 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_2_3 : chk 2500 (591 * 100000) 1000000 10 323584 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_3_0 : chk 2500 (591 * 100000) 1000000 10 315392 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_3_1 : chk 2500 (591 * 100000) 1000000 10 315392 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_3_2 : chk 2500 (591 * 100000) 1000000 10 323584 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_2_3_3 : chk 2500 (591 * 100000) 1000000 10 323584 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_0_0 : chk 2500 (591 * 100000) 1000000 10 299008 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_0_1 : chk 2500 (591 * 100000) 1000000 10 299008 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_0_2 : chk 2500 (591 * 100000) 1000000 10 307200 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_0_3 : chk 2500 (591 * 100000) 1000000 10 307200 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_1_0 : chk 2500 (591 * 100000) 1000000 10 299008 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_1_1 : chk 2500 (591 * 100000) 1000000 10 299008 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_1_2 : chk 2500 (591 * 100000) 1000000 10 307200 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_1_3 : chk 2500 (591 * 100000) 1000000 10 307200 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_2_0 : chk 2500 (591 * 100000) 1000000 10 315392 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_2_1 : chk 2500 (591 * 100000) 1000000 10 315392 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_2_2 : chk 2500 (591 * 100000) 1000000 10 323584 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_2_3 : chk 2500 (591 * 100000) 1000000 10 323584 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_3_0 : chk 2500 (591 * 100000) 1000000 10 315392 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_3_1 : chk 2500 (591 * 100000) 1000000 10 315392 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_3_2 : chk 2500 (591 * 100000) 1000000 10 323584 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_1_3_3_3 : chk 2500 (591 * 100000) 1000000 10 323584 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_0_0 : chk 2500 (591 * 100000) 1000000 10 331776 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_0_1 : chk 2500 (591 * 100000) 1000000 10 331776 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_0_2 : chk 2500 (591 * 100000) 1000000 10 339968 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_0_3 : chk 2500 (591 * 100000) 1000000 10 339968 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_1_0 : chk 2500 (591 * 100000) 1000000 10 331776 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_1_1 : chk 2500 (591 * 100000) 1000000 10 331776 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_1_2 : chk 2500 (591 * 100000) 1000000 10 339968 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_1_3 : chk 2500 (591 * 100000) 1000000 10 339968 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_2_0 : chk 2500 (591 * 100000) 1000000 10 348160 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_2_1 : chk 2500 (591 * 100000) 1000000 10 348160 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_2_2 : chk 2500 (591 * 100000) 1000000 10 356352 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_2_3 : chk 2500 (591 * 100000) 1000000 10 356352 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_3_0 : chk 2500 (591 * 100000) 1000000 10 348160 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_3_1 : chk 2500 (591 * 100000) 1000000 10 348160 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_3_2 : chk 2500 (591 * 100000) 1000000 10 356352 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_0_3_3 : chk 2500 (591 * 100000) 1000000 10 356352 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_0_0 : chk 2500 (591 * 100000) 1000000 10 331776 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_0_1 : chk 2500 (591 * 100000) 1000000 10 331776 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_0_2 : chk 2500 (591 * 100000) 1000000 10 339968 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_0_3 : chk 2500 (591 * 100000) 1000000 10 339968 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_1_0 : chk 2500 (591 * 100000) 1000000 10 331776 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_1_1 : chk 2500 (591 * 100000) 1000000 10 331776 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_1_2 : chk 2500 (591 * 100000) 1000000 10 339968 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_1_3 : chk 2500 (591 * 100000) 1000000 10 339968 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_2_0 : chk 2500 (591 * 100000) 1000000 10 348160 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_2_1 : chk 2500 (591 * 100000) 1000000 10 348160 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_2_2 : chk 2500 (591 * 100000) 1000000 10 356352 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_2_3 : chk 2500 (591 * 100000) 1000000 10 356352 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_3_0 : chk 2500 (591 * 100000) 1000000 10 348160 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_3_1 : chk 2500 (591 * 100000) 1000000 10 348160 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_3_2 : chk 2500 (591 * 100000) 1000000 10 356352 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_1_3_3 : chk 2500 (591 * 100000) 1000000 10 356352 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_0_0 : chk 2500 (591 * 100000) 1000000 10 364544 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_0_1 : chk 2500 (591 * 100000) 1000000 10 364544 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_0_2 : chk 2500 (591 * 100000) 1000000 10 372736 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_0_3 : chk 2500 (591 * 100000) 1000000 10 372736 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_1_0 : chk 2500 (591 * 100000) 1000000 10 364544 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_1_1 : chk 2500 (591 * 100000) 1000000 10 364544 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_1_2 : chk 2500 (591 * 100000) 1000000 10 372736 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_1_3 : chk 2500 (591 * 100000) 1000000 10 372736 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_2_0 : chk 2500 (591 * 100000) 1000000 10 380928 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_2_1 : chk 2500 (591 * 100000) 1000000 10 380928 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_2_2 : chk 2500 (591 * 100000) 1000000 10 389120 266240 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_2_3 : chk 2500 (591 * 100000) 1000000 10 389120 274432 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_3_0 : chk 2500 (591 * 100000) 1000000 10 380928 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_3_1 : chk 2500 (591 * 100000) 1000000 10 380928 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_3_2 : chk 2500 (591 * 100000) 1000000 10 389120 282624 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_2_3_3 : chk 2500 (591 * 100000) 1000000 10 389120 290816 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_0_0 : chk 2500 (591 * 100000) 1000000 10 364544 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_0_1 : chk 2500 (591 * 100000) 1000000 10 364544 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_0_2 : chk 2500 (591 * 100000) 1000000 10 372736 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_0_3 : chk 2500 (591 * 100000) 1000000 10 372736 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_1_0 : chk 2500 (591 * 100000) 1000000 10 364544 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_1_1 : chk 2500 (591 * 100000) 1000000 10 364544 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_1_2 : chk 2500 (591 * 100000) 1000000 10 372736 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_1_3 : chk 2500 (591 * 100000) 1000000 10 372736 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_2_0 : chk 2500 (591 * 100000) 1000000 10 380928 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_2_1 : chk 2500 (591 * 100000) 1000000 10 380928 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_2_2 : chk 2500 (591 * 100000) 1000000 10 389120 299008 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_2_3 : chk 2500 (591 * 100000) 1000000 10 389120 307200 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_3_0 : chk 2500 (591 * 100000) 1000000 10 380928 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_3_1 : chk 2500 (591 * 100000) 1000000 10 380928 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_3_2 : chk 2500 (591 * 100000) 1000000 10 389120 315392 4096 5793 pts = true := by
  decide +kernel

theorem c_3_2_3_3_3 : chk 2500 (591 * 100000) 1000000 10 389120 323584 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_0_0 : chk 2500 (591 * 100000) 1000000 10 331776 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_0_1 : chk 2500 (591 * 100000) 1000000 10 331776 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_0_2 : chk 2500 (591 * 100000) 1000000 10 339968 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_0_3 : chk 2500 (591 * 100000) 1000000 10 339968 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_1_0 : chk 2500 (591 * 100000) 1000000 10 331776 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_1_1 : chk 2500 (591 * 100000) 1000000 10 331776 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_1_2 : chk 2500 (591 * 100000) 1000000 10 339968 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_1_3 : chk 2500 (591 * 100000) 1000000 10 339968 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_2_0 : chk 2500 (591 * 100000) 1000000 10 348160 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_2_1 : chk 2500 (591 * 100000) 1000000 10 348160 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_2_2 : chk 2500 (591 * 100000) 1000000 10 356352 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_2_3 : chk 2500 (591 * 100000) 1000000 10 356352 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_3_0 : chk 2500 (591 * 100000) 1000000 10 348160 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_3_1 : chk 2500 (591 * 100000) 1000000 10 348160 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_3_2 : chk 2500 (591 * 100000) 1000000 10 356352 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_0_3_3 : chk 2500 (591 * 100000) 1000000 10 356352 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_0_0 : chk 2500 (591 * 100000) 1000000 10 331776 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_0_1 : chk 2500 (591 * 100000) 1000000 10 331776 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_0_2 : chk 2500 (591 * 100000) 1000000 10 339968 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_0_3 : chk 2500 (591 * 100000) 1000000 10 339968 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_1_0 : chk 2500 (591 * 100000) 1000000 10 331776 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_1_1 : chk 2500 (591 * 100000) 1000000 10 331776 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_1_2 : chk 2500 (591 * 100000) 1000000 10 339968 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_1_3 : chk 2500 (591 * 100000) 1000000 10 339968 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_2_0 : chk 2500 (591 * 100000) 1000000 10 348160 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_2_1 : chk 2500 (591 * 100000) 1000000 10 348160 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_2_2 : chk 2500 (591 * 100000) 1000000 10 356352 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_2_3 : chk 2500 (591 * 100000) 1000000 10 356352 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_3_0 : chk 2500 (591 * 100000) 1000000 10 348160 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_3_1 : chk 2500 (591 * 100000) 1000000 10 348160 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_3_2 : chk 2500 (591 * 100000) 1000000 10 356352 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_1_3_3 : chk 2500 (591 * 100000) 1000000 10 356352 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_0_0 : chk 2500 (591 * 100000) 1000000 10 364544 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_0_1 : chk 2500 (591 * 100000) 1000000 10 364544 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_0_2 : chk 2500 (591 * 100000) 1000000 10 372736 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_0_3 : chk 2500 (591 * 100000) 1000000 10 372736 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_1_0 : chk 2500 (591 * 100000) 1000000 10 364544 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_1_1 : chk 2500 (591 * 100000) 1000000 10 364544 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_1_2 : chk 2500 (591 * 100000) 1000000 10 372736 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_1_3 : chk 2500 (591 * 100000) 1000000 10 372736 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_2_0 : chk 2500 (591 * 100000) 1000000 10 380928 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_2_1 : chk 2500 (591 * 100000) 1000000 10 380928 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_2_2 : chk 2500 (591 * 100000) 1000000 10 389120 331776 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_2_3 : chk 2500 (591 * 100000) 1000000 10 389120 339968 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_3_0 : chk 2500 (591 * 100000) 1000000 10 380928 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_3_1 : chk 2500 (591 * 100000) 1000000 10 380928 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_3_2 : chk 2500 (591 * 100000) 1000000 10 389120 348160 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_2_3_3 : chk 2500 (591 * 100000) 1000000 10 389120 356352 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_0_0 : chk 2500 (591 * 100000) 1000000 10 364544 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_0_1 : chk 2500 (591 * 100000) 1000000 10 364544 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_0_2 : chk 2500 (591 * 100000) 1000000 10 372736 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_0_3 : chk 2500 (591 * 100000) 1000000 10 372736 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_1_0 : chk 2500 (591 * 100000) 1000000 10 364544 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_1_1 : chk 2500 (591 * 100000) 1000000 10 364544 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_1_2 : chk 2500 (591 * 100000) 1000000 10 372736 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_1_3 : chk 2500 (591 * 100000) 1000000 10 372736 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_2_0 : chk 2500 (591 * 100000) 1000000 10 380928 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_2_1 : chk 2500 (591 * 100000) 1000000 10 380928 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_2_2 : chk 2500 (591 * 100000) 1000000 10 389120 364544 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_2_3 : chk 2500 (591 * 100000) 1000000 10 389120 372736 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_3_0 : chk 2500 (591 * 100000) 1000000 10 380928 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_3_1 : chk 2500 (591 * 100000) 1000000 10 380928 389120 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_3_2 : chk 2500 (591 * 100000) 1000000 10 389120 380928 4096 5793 pts = true := by
  decide +kernel

theorem c_3_3_3_3_3 : chk 2500 (591 * 100000) 1000000 10 389120 389120 4096 5793 pts = true := by
  decide +kernel

theorem hq3 : chk 2500 (591 * 100000) 1000000 14 327680 327680 65536 92682 pts = true :=
  (chk_node (f := 13) (h := 32768) (r2 := 46341) (xl := 294912) (xr := 360448) (yl := 294912) (yr := 360448) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 12) (h := 16384) (r2 := 23171) (xl := 278528) (xr := 311296) (yl := 278528) (yr := 311296) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 270336) (xr := 286720) (yl := 270336) (yr := 286720) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 266240) (xr := 274432) (yl := 266240) (yr := 274432) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_0_0_0
    c_3_0_0_0_1
    c_3_0_0_0_2
    c_3_0_0_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 266240) (xr := 274432) (yl := 282624) (yr := 290816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_0_1_0
    c_3_0_0_1_1
    c_3_0_0_1_2
    c_3_0_0_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 282624) (xr := 290816) (yl := 266240) (yr := 274432) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_0_2_0
    c_3_0_0_2_1
    c_3_0_0_2_2
    c_3_0_0_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 282624) (xr := 290816) (yl := 282624) (yr := 290816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_0_3_0
    c_3_0_0_3_1
    c_3_0_0_3_2
    c_3_0_0_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 270336) (xr := 286720) (yl := 303104) (yr := 319488) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 266240) (xr := 274432) (yl := 299008) (yr := 307200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_1_0_0
    c_3_0_1_0_1
    c_3_0_1_0_2
    c_3_0_1_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 266240) (xr := 274432) (yl := 315392) (yr := 323584) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_1_1_0
    c_3_0_1_1_1
    c_3_0_1_1_2
    c_3_0_1_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 282624) (xr := 290816) (yl := 299008) (yr := 307200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_1_2_0
    c_3_0_1_2_1
    c_3_0_1_2_2
    c_3_0_1_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 282624) (xr := 290816) (yl := 315392) (yr := 323584) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_1_3_0
    c_3_0_1_3_1
    c_3_0_1_3_2
    c_3_0_1_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 303104) (xr := 319488) (yl := 270336) (yr := 286720) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 299008) (xr := 307200) (yl := 266240) (yr := 274432) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_2_0_0
    c_3_0_2_0_1
    c_3_0_2_0_2
    c_3_0_2_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 299008) (xr := 307200) (yl := 282624) (yr := 290816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_2_1_0
    c_3_0_2_1_1
    c_3_0_2_1_2
    c_3_0_2_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 315392) (xr := 323584) (yl := 266240) (yr := 274432) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_2_2_0
    c_3_0_2_2_1
    c_3_0_2_2_2
    c_3_0_2_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 315392) (xr := 323584) (yl := 282624) (yr := 290816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_2_3_0
    c_3_0_2_3_1
    c_3_0_2_3_2
    c_3_0_2_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 303104) (xr := 319488) (yl := 303104) (yr := 319488) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 299008) (xr := 307200) (yl := 299008) (yr := 307200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_3_0_0
    c_3_0_3_0_1
    c_3_0_3_0_2
    c_3_0_3_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 299008) (xr := 307200) (yl := 315392) (yr := 323584) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_3_1_0
    c_3_0_3_1_1
    c_3_0_3_1_2
    c_3_0_3_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 315392) (xr := 323584) (yl := 299008) (yr := 307200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_3_2_0
    c_3_0_3_2_1
    c_3_0_3_2_2
    c_3_0_3_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 315392) (xr := 323584) (yl := 315392) (yr := 323584) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_0_3_3_0
    c_3_0_3_3_1
    c_3_0_3_3_2
    c_3_0_3_3_3)))
    (chk_node (f := 12) (h := 16384) (r2 := 23171) (xl := 278528) (xr := 311296) (yl := 344064) (yr := 376832) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 270336) (xr := 286720) (yl := 335872) (yr := 352256) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 266240) (xr := 274432) (yl := 331776) (yr := 339968) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_0_0_0
    c_3_1_0_0_1
    c_3_1_0_0_2
    c_3_1_0_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 266240) (xr := 274432) (yl := 348160) (yr := 356352) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_0_1_0
    c_3_1_0_1_1
    c_3_1_0_1_2
    c_3_1_0_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 282624) (xr := 290816) (yl := 331776) (yr := 339968) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_0_2_0
    c_3_1_0_2_1
    c_3_1_0_2_2
    c_3_1_0_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 282624) (xr := 290816) (yl := 348160) (yr := 356352) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_0_3_0
    c_3_1_0_3_1
    c_3_1_0_3_2
    c_3_1_0_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 270336) (xr := 286720) (yl := 368640) (yr := 385024) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 266240) (xr := 274432) (yl := 364544) (yr := 372736) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_1_0_0
    c_3_1_1_0_1
    c_3_1_1_0_2
    c_3_1_1_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 266240) (xr := 274432) (yl := 380928) (yr := 389120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_1_1_0
    c_3_1_1_1_1
    c_3_1_1_1_2
    c_3_1_1_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 282624) (xr := 290816) (yl := 364544) (yr := 372736) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_1_2_0
    c_3_1_1_2_1
    c_3_1_1_2_2
    c_3_1_1_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 282624) (xr := 290816) (yl := 380928) (yr := 389120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_1_3_0
    c_3_1_1_3_1
    c_3_1_1_3_2
    c_3_1_1_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 303104) (xr := 319488) (yl := 335872) (yr := 352256) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 299008) (xr := 307200) (yl := 331776) (yr := 339968) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_2_0_0
    c_3_1_2_0_1
    c_3_1_2_0_2
    c_3_1_2_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 299008) (xr := 307200) (yl := 348160) (yr := 356352) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_2_1_0
    c_3_1_2_1_1
    c_3_1_2_1_2
    c_3_1_2_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 315392) (xr := 323584) (yl := 331776) (yr := 339968) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_2_2_0
    c_3_1_2_2_1
    c_3_1_2_2_2
    c_3_1_2_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 315392) (xr := 323584) (yl := 348160) (yr := 356352) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_2_3_0
    c_3_1_2_3_1
    c_3_1_2_3_2
    c_3_1_2_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 303104) (xr := 319488) (yl := 368640) (yr := 385024) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 299008) (xr := 307200) (yl := 364544) (yr := 372736) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_3_0_0
    c_3_1_3_0_1
    c_3_1_3_0_2
    c_3_1_3_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 299008) (xr := 307200) (yl := 380928) (yr := 389120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_3_1_0
    c_3_1_3_1_1
    c_3_1_3_1_2
    c_3_1_3_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 315392) (xr := 323584) (yl := 364544) (yr := 372736) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_3_2_0
    c_3_1_3_2_1
    c_3_1_3_2_2
    c_3_1_3_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 315392) (xr := 323584) (yl := 380928) (yr := 389120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_1_3_3_0
    c_3_1_3_3_1
    c_3_1_3_3_2
    c_3_1_3_3_3)))
    (chk_node (f := 12) (h := 16384) (r2 := 23171) (xl := 344064) (xr := 376832) (yl := 278528) (yr := 311296) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 335872) (xr := 352256) (yl := 270336) (yr := 286720) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 331776) (xr := 339968) (yl := 266240) (yr := 274432) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_0_0_0
    c_3_2_0_0_1
    c_3_2_0_0_2
    c_3_2_0_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 331776) (xr := 339968) (yl := 282624) (yr := 290816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_0_1_0
    c_3_2_0_1_1
    c_3_2_0_1_2
    c_3_2_0_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 348160) (xr := 356352) (yl := 266240) (yr := 274432) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_0_2_0
    c_3_2_0_2_1
    c_3_2_0_2_2
    c_3_2_0_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 348160) (xr := 356352) (yl := 282624) (yr := 290816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_0_3_0
    c_3_2_0_3_1
    c_3_2_0_3_2
    c_3_2_0_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 335872) (xr := 352256) (yl := 303104) (yr := 319488) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 331776) (xr := 339968) (yl := 299008) (yr := 307200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_1_0_0
    c_3_2_1_0_1
    c_3_2_1_0_2
    c_3_2_1_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 331776) (xr := 339968) (yl := 315392) (yr := 323584) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_1_1_0
    c_3_2_1_1_1
    c_3_2_1_1_2
    c_3_2_1_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 348160) (xr := 356352) (yl := 299008) (yr := 307200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_1_2_0
    c_3_2_1_2_1
    c_3_2_1_2_2
    c_3_2_1_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 348160) (xr := 356352) (yl := 315392) (yr := 323584) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_1_3_0
    c_3_2_1_3_1
    c_3_2_1_3_2
    c_3_2_1_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 368640) (xr := 385024) (yl := 270336) (yr := 286720) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 364544) (xr := 372736) (yl := 266240) (yr := 274432) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_2_0_0
    c_3_2_2_0_1
    c_3_2_2_0_2
    c_3_2_2_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 364544) (xr := 372736) (yl := 282624) (yr := 290816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_2_1_0
    c_3_2_2_1_1
    c_3_2_2_1_2
    c_3_2_2_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 380928) (xr := 389120) (yl := 266240) (yr := 274432) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_2_2_0
    c_3_2_2_2_1
    c_3_2_2_2_2
    c_3_2_2_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 380928) (xr := 389120) (yl := 282624) (yr := 290816) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_2_3_0
    c_3_2_2_3_1
    c_3_2_2_3_2
    c_3_2_2_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 368640) (xr := 385024) (yl := 303104) (yr := 319488) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 364544) (xr := 372736) (yl := 299008) (yr := 307200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_3_0_0
    c_3_2_3_0_1
    c_3_2_3_0_2
    c_3_2_3_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 364544) (xr := 372736) (yl := 315392) (yr := 323584) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_3_1_0
    c_3_2_3_1_1
    c_3_2_3_1_2
    c_3_2_3_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 380928) (xr := 389120) (yl := 299008) (yr := 307200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_3_2_0
    c_3_2_3_2_1
    c_3_2_3_2_2
    c_3_2_3_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 380928) (xr := 389120) (yl := 315392) (yr := 323584) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_2_3_3_0
    c_3_2_3_3_1
    c_3_2_3_3_2
    c_3_2_3_3_3)))
    (chk_node (f := 12) (h := 16384) (r2 := 23171) (xl := 344064) (xr := 376832) (yl := 344064) (yr := 376832) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 335872) (xr := 352256) (yl := 335872) (yr := 352256) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 331776) (xr := 339968) (yl := 331776) (yr := 339968) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_0_0_0
    c_3_3_0_0_1
    c_3_3_0_0_2
    c_3_3_0_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 331776) (xr := 339968) (yl := 348160) (yr := 356352) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_0_1_0
    c_3_3_0_1_1
    c_3_3_0_1_2
    c_3_3_0_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 348160) (xr := 356352) (yl := 331776) (yr := 339968) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_0_2_0
    c_3_3_0_2_1
    c_3_3_0_2_2
    c_3_3_0_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 348160) (xr := 356352) (yl := 348160) (yr := 356352) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_0_3_0
    c_3_3_0_3_1
    c_3_3_0_3_2
    c_3_3_0_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 335872) (xr := 352256) (yl := 368640) (yr := 385024) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 331776) (xr := 339968) (yl := 364544) (yr := 372736) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_1_0_0
    c_3_3_1_0_1
    c_3_3_1_0_2
    c_3_3_1_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 331776) (xr := 339968) (yl := 380928) (yr := 389120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_1_1_0
    c_3_3_1_1_1
    c_3_3_1_1_2
    c_3_3_1_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 348160) (xr := 356352) (yl := 364544) (yr := 372736) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_1_2_0
    c_3_3_1_2_1
    c_3_3_1_2_2
    c_3_3_1_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 348160) (xr := 356352) (yl := 380928) (yr := 389120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_1_3_0
    c_3_3_1_3_1
    c_3_3_1_3_2
    c_3_3_1_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 368640) (xr := 385024) (yl := 335872) (yr := 352256) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 364544) (xr := 372736) (yl := 331776) (yr := 339968) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_2_0_0
    c_3_3_2_0_1
    c_3_3_2_0_2
    c_3_3_2_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 364544) (xr := 372736) (yl := 348160) (yr := 356352) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_2_1_0
    c_3_3_2_1_1
    c_3_3_2_1_2
    c_3_3_2_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 380928) (xr := 389120) (yl := 331776) (yr := 339968) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_2_2_0
    c_3_3_2_2_1
    c_3_3_2_2_2
    c_3_3_2_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 380928) (xr := 389120) (yl := 348160) (yr := 356352) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_2_3_0
    c_3_3_2_3_1
    c_3_3_2_3_2
    c_3_3_2_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 368640) (xr := 385024) (yl := 368640) (yr := 385024) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 364544) (xr := 372736) (yl := 364544) (yr := 372736) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_3_0_0
    c_3_3_3_0_1
    c_3_3_3_0_2
    c_3_3_3_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 364544) (xr := 372736) (yl := 380928) (yr := 389120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_3_1_0
    c_3_3_3_1_1
    c_3_3_3_1_2
    c_3_3_3_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 380928) (xr := 389120) (yl := 364544) (yr := 372736) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_3_2_0
    c_3_3_3_2_1
    c_3_3_3_2_2
    c_3_3_3_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 380928) (xr := 389120) (yl := 380928) (yr := 389120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_3_3_3_3_0
    c_3_3_3_3_1
    c_3_3_3_3_2
    c_3_3_3_3_3))))

end LeapsInBounds.Proofs.DiskCoveringWeights22b
