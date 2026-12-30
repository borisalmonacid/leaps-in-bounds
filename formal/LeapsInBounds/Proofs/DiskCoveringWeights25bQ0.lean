import LeapsInBounds.Proofs.DiskCoveringWeights25bPts

/-! Quadrant 0 of the check for `DiskCoveringWeights25b`: the squares of centers in this quadrant are split into
256 cells, each checked by the kernel. -/

namespace LeapsInBounds.Proofs.DiskCoveringWeights25b

open LeapsInBounds.Proofs.DiskCoveringWeights

theorem c_0_0_0_0_0 : chk 2500 (551 * 100000) 1000000 10 135168 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_0_1 : chk 2500 (551 * 100000) 1000000 10 135168 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_0_2 : chk 2500 (551 * 100000) 1000000 10 143360 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_0_3 : chk 2500 (551 * 100000) 1000000 10 143360 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_1_0 : chk 2500 (551 * 100000) 1000000 10 135168 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_1_1 : chk 2500 (551 * 100000) 1000000 10 135168 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_1_2 : chk 2500 (551 * 100000) 1000000 10 143360 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_1_3 : chk 2500 (551 * 100000) 1000000 10 143360 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_2_0 : chk 2500 (551 * 100000) 1000000 10 151552 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_2_1 : chk 2500 (551 * 100000) 1000000 10 151552 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_2_2 : chk 2500 (551 * 100000) 1000000 10 159744 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_2_3 : chk 2500 (551 * 100000) 1000000 10 159744 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_3_0 : chk 2500 (551 * 100000) 1000000 10 151552 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_3_1 : chk 2500 (551 * 100000) 1000000 10 151552 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_3_2 : chk 2500 (551 * 100000) 1000000 10 159744 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_0_3_3 : chk 2500 (551 * 100000) 1000000 10 159744 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_0_0 : chk 2500 (551 * 100000) 1000000 10 135168 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_0_1 : chk 2500 (551 * 100000) 1000000 10 135168 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_0_2 : chk 2500 (551 * 100000) 1000000 10 143360 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_0_3 : chk 2500 (551 * 100000) 1000000 10 143360 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_1_0 : chk 2500 (551 * 100000) 1000000 10 135168 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_1_1 : chk 2500 (551 * 100000) 1000000 10 135168 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_1_2 : chk 2500 (551 * 100000) 1000000 10 143360 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_1_3 : chk 2500 (551 * 100000) 1000000 10 143360 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_2_0 : chk 2500 (551 * 100000) 1000000 10 151552 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_2_1 : chk 2500 (551 * 100000) 1000000 10 151552 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_2_2 : chk 2500 (551 * 100000) 1000000 10 159744 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_2_3 : chk 2500 (551 * 100000) 1000000 10 159744 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_3_0 : chk 2500 (551 * 100000) 1000000 10 151552 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_3_1 : chk 2500 (551 * 100000) 1000000 10 151552 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_3_2 : chk 2500 (551 * 100000) 1000000 10 159744 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_1_3_3 : chk 2500 (551 * 100000) 1000000 10 159744 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_0_0 : chk 2500 (551 * 100000) 1000000 10 167936 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_0_1 : chk 2500 (551 * 100000) 1000000 10 167936 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_0_2 : chk 2500 (551 * 100000) 1000000 10 176128 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_0_3 : chk 2500 (551 * 100000) 1000000 10 176128 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_1_0 : chk 2500 (551 * 100000) 1000000 10 167936 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_1_1 : chk 2500 (551 * 100000) 1000000 10 167936 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_1_2 : chk 2500 (551 * 100000) 1000000 10 176128 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_1_3 : chk 2500 (551 * 100000) 1000000 10 176128 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_2_0 : chk 2500 (551 * 100000) 1000000 10 184320 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_2_1 : chk 2500 (551 * 100000) 1000000 10 184320 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_2_2 : chk 2500 (551 * 100000) 1000000 10 192512 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_2_3 : chk 2500 (551 * 100000) 1000000 10 192512 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_3_0 : chk 2500 (551 * 100000) 1000000 10 184320 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_3_1 : chk 2500 (551 * 100000) 1000000 10 184320 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_3_2 : chk 2500 (551 * 100000) 1000000 10 192512 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_2_3_3 : chk 2500 (551 * 100000) 1000000 10 192512 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_0_0 : chk 2500 (551 * 100000) 1000000 10 167936 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_0_1 : chk 2500 (551 * 100000) 1000000 10 167936 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_0_2 : chk 2500 (551 * 100000) 1000000 10 176128 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_0_3 : chk 2500 (551 * 100000) 1000000 10 176128 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_1_0 : chk 2500 (551 * 100000) 1000000 10 167936 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_1_1 : chk 2500 (551 * 100000) 1000000 10 167936 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_1_2 : chk 2500 (551 * 100000) 1000000 10 176128 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_1_3 : chk 2500 (551 * 100000) 1000000 10 176128 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_2_0 : chk 2500 (551 * 100000) 1000000 10 184320 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_2_1 : chk 2500 (551 * 100000) 1000000 10 184320 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_2_2 : chk 2500 (551 * 100000) 1000000 10 192512 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_2_3 : chk 2500 (551 * 100000) 1000000 10 192512 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_3_0 : chk 2500 (551 * 100000) 1000000 10 184320 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_3_1 : chk 2500 (551 * 100000) 1000000 10 184320 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_3_2 : chk 2500 (551 * 100000) 1000000 10 192512 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_0_3_3_3 : chk 2500 (551 * 100000) 1000000 10 192512 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_0_0 : chk 2500 (551 * 100000) 1000000 10 135168 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_0_1 : chk 2500 (551 * 100000) 1000000 10 135168 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_0_2 : chk 2500 (551 * 100000) 1000000 10 143360 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_0_3 : chk 2500 (551 * 100000) 1000000 10 143360 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_1_0 : chk 2500 (551 * 100000) 1000000 10 135168 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_1_1 : chk 2500 (551 * 100000) 1000000 10 135168 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_1_2 : chk 2500 (551 * 100000) 1000000 10 143360 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_1_3 : chk 2500 (551 * 100000) 1000000 10 143360 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_2_0 : chk 2500 (551 * 100000) 1000000 10 151552 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_2_1 : chk 2500 (551 * 100000) 1000000 10 151552 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_2_2 : chk 2500 (551 * 100000) 1000000 10 159744 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_2_3 : chk 2500 (551 * 100000) 1000000 10 159744 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_3_0 : chk 2500 (551 * 100000) 1000000 10 151552 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_3_1 : chk 2500 (551 * 100000) 1000000 10 151552 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_3_2 : chk 2500 (551 * 100000) 1000000 10 159744 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_0_3_3 : chk 2500 (551 * 100000) 1000000 10 159744 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_0_0 : chk 2500 (551 * 100000) 1000000 10 135168 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_0_1 : chk 2500 (551 * 100000) 1000000 10 135168 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_0_2 : chk 2500 (551 * 100000) 1000000 10 143360 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_0_3 : chk 2500 (551 * 100000) 1000000 10 143360 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_1_0 : chk 2500 (551 * 100000) 1000000 10 135168 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_1_1 : chk 2500 (551 * 100000) 1000000 10 135168 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_1_2 : chk 2500 (551 * 100000) 1000000 10 143360 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_1_3 : chk 2500 (551 * 100000) 1000000 10 143360 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_2_0 : chk 2500 (551 * 100000) 1000000 10 151552 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_2_1 : chk 2500 (551 * 100000) 1000000 10 151552 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_2_2 : chk 2500 (551 * 100000) 1000000 10 159744 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_2_3 : chk 2500 (551 * 100000) 1000000 10 159744 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_3_0 : chk 2500 (551 * 100000) 1000000 10 151552 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_3_1 : chk 2500 (551 * 100000) 1000000 10 151552 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_3_2 : chk 2500 (551 * 100000) 1000000 10 159744 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_1_3_3 : chk 2500 (551 * 100000) 1000000 10 159744 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_0_0 : chk 2500 (551 * 100000) 1000000 10 167936 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_0_1 : chk 2500 (551 * 100000) 1000000 10 167936 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_0_2 : chk 2500 (551 * 100000) 1000000 10 176128 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_0_3 : chk 2500 (551 * 100000) 1000000 10 176128 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_1_0 : chk 2500 (551 * 100000) 1000000 10 167936 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_1_1 : chk 2500 (551 * 100000) 1000000 10 167936 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_1_2 : chk 2500 (551 * 100000) 1000000 10 176128 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_1_3 : chk 2500 (551 * 100000) 1000000 10 176128 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_2_0 : chk 2500 (551 * 100000) 1000000 10 184320 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_2_1 : chk 2500 (551 * 100000) 1000000 10 184320 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_2_2 : chk 2500 (551 * 100000) 1000000 10 192512 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_2_3 : chk 2500 (551 * 100000) 1000000 10 192512 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_3_0 : chk 2500 (551 * 100000) 1000000 10 184320 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_3_1 : chk 2500 (551 * 100000) 1000000 10 184320 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_3_2 : chk 2500 (551 * 100000) 1000000 10 192512 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_2_3_3 : chk 2500 (551 * 100000) 1000000 10 192512 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_0_0 : chk 2500 (551 * 100000) 1000000 10 167936 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_0_1 : chk 2500 (551 * 100000) 1000000 10 167936 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_0_2 : chk 2500 (551 * 100000) 1000000 10 176128 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_0_3 : chk 2500 (551 * 100000) 1000000 10 176128 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_1_0 : chk 2500 (551 * 100000) 1000000 10 167936 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_1_1 : chk 2500 (551 * 100000) 1000000 10 167936 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_1_2 : chk 2500 (551 * 100000) 1000000 10 176128 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_1_3 : chk 2500 (551 * 100000) 1000000 10 176128 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_2_0 : chk 2500 (551 * 100000) 1000000 10 184320 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_2_1 : chk 2500 (551 * 100000) 1000000 10 184320 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_2_2 : chk 2500 (551 * 100000) 1000000 10 192512 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_2_3 : chk 2500 (551 * 100000) 1000000 10 192512 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_3_0 : chk 2500 (551 * 100000) 1000000 10 184320 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_3_1 : chk 2500 (551 * 100000) 1000000 10 184320 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_3_2 : chk 2500 (551 * 100000) 1000000 10 192512 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_1_3_3_3 : chk 2500 (551 * 100000) 1000000 10 192512 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_0_0 : chk 2500 (551 * 100000) 1000000 10 200704 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_0_1 : chk 2500 (551 * 100000) 1000000 10 200704 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_0_2 : chk 2500 (551 * 100000) 1000000 10 208896 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_0_3 : chk 2500 (551 * 100000) 1000000 10 208896 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_1_0 : chk 2500 (551 * 100000) 1000000 10 200704 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_1_1 : chk 2500 (551 * 100000) 1000000 10 200704 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_1_2 : chk 2500 (551 * 100000) 1000000 10 208896 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_1_3 : chk 2500 (551 * 100000) 1000000 10 208896 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_2_0 : chk 2500 (551 * 100000) 1000000 10 217088 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_2_1 : chk 2500 (551 * 100000) 1000000 10 217088 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_2_2 : chk 2500 (551 * 100000) 1000000 10 225280 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_2_3 : chk 2500 (551 * 100000) 1000000 10 225280 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_3_0 : chk 2500 (551 * 100000) 1000000 10 217088 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_3_1 : chk 2500 (551 * 100000) 1000000 10 217088 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_3_2 : chk 2500 (551 * 100000) 1000000 10 225280 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_0_3_3 : chk 2500 (551 * 100000) 1000000 10 225280 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_0_0 : chk 2500 (551 * 100000) 1000000 10 200704 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_0_1 : chk 2500 (551 * 100000) 1000000 10 200704 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_0_2 : chk 2500 (551 * 100000) 1000000 10 208896 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_0_3 : chk 2500 (551 * 100000) 1000000 10 208896 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_1_0 : chk 2500 (551 * 100000) 1000000 10 200704 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_1_1 : chk 2500 (551 * 100000) 1000000 10 200704 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_1_2 : chk 2500 (551 * 100000) 1000000 10 208896 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_1_3 : chk 2500 (551 * 100000) 1000000 10 208896 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_2_0 : chk 2500 (551 * 100000) 1000000 10 217088 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_2_1 : chk 2500 (551 * 100000) 1000000 10 217088 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_2_2 : chk 2500 (551 * 100000) 1000000 10 225280 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_2_3 : chk 2500 (551 * 100000) 1000000 10 225280 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_3_0 : chk 2500 (551 * 100000) 1000000 10 217088 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_3_1 : chk 2500 (551 * 100000) 1000000 10 217088 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_3_2 : chk 2500 (551 * 100000) 1000000 10 225280 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_1_3_3 : chk 2500 (551 * 100000) 1000000 10 225280 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_0_0 : chk 2500 (551 * 100000) 1000000 10 233472 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_0_1 : chk 2500 (551 * 100000) 1000000 10 233472 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_0_2 : chk 2500 (551 * 100000) 1000000 10 241664 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_0_3 : chk 2500 (551 * 100000) 1000000 10 241664 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_1_0 : chk 2500 (551 * 100000) 1000000 10 233472 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_1_1 : chk 2500 (551 * 100000) 1000000 10 233472 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_1_2 : chk 2500 (551 * 100000) 1000000 10 241664 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_1_3 : chk 2500 (551 * 100000) 1000000 10 241664 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_2_0 : chk 2500 (551 * 100000) 1000000 10 249856 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_2_1 : chk 2500 (551 * 100000) 1000000 10 249856 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_2_2 : chk 2500 (551 * 100000) 1000000 10 258048 135168 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_2_3 : chk 2500 (551 * 100000) 1000000 10 258048 143360 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_3_0 : chk 2500 (551 * 100000) 1000000 10 249856 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_3_1 : chk 2500 (551 * 100000) 1000000 10 249856 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_3_2 : chk 2500 (551 * 100000) 1000000 10 258048 151552 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_2_3_3 : chk 2500 (551 * 100000) 1000000 10 258048 159744 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_0_0 : chk 2500 (551 * 100000) 1000000 10 233472 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_0_1 : chk 2500 (551 * 100000) 1000000 10 233472 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_0_2 : chk 2500 (551 * 100000) 1000000 10 241664 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_0_3 : chk 2500 (551 * 100000) 1000000 10 241664 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_1_0 : chk 2500 (551 * 100000) 1000000 10 233472 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_1_1 : chk 2500 (551 * 100000) 1000000 10 233472 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_1_2 : chk 2500 (551 * 100000) 1000000 10 241664 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_1_3 : chk 2500 (551 * 100000) 1000000 10 241664 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_2_0 : chk 2500 (551 * 100000) 1000000 10 249856 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_2_1 : chk 2500 (551 * 100000) 1000000 10 249856 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_2_2 : chk 2500 (551 * 100000) 1000000 10 258048 167936 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_2_3 : chk 2500 (551 * 100000) 1000000 10 258048 176128 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_3_0 : chk 2500 (551 * 100000) 1000000 10 249856 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_3_1 : chk 2500 (551 * 100000) 1000000 10 249856 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_3_2 : chk 2500 (551 * 100000) 1000000 10 258048 184320 4096 5793 pts = true := by
  decide +kernel

theorem c_0_2_3_3_3 : chk 2500 (551 * 100000) 1000000 10 258048 192512 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_0_0 : chk 2500 (551 * 100000) 1000000 10 200704 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_0_1 : chk 2500 (551 * 100000) 1000000 10 200704 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_0_2 : chk 2500 (551 * 100000) 1000000 10 208896 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_0_3 : chk 2500 (551 * 100000) 1000000 10 208896 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_1_0 : chk 2500 (551 * 100000) 1000000 10 200704 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_1_1 : chk 2500 (551 * 100000) 1000000 10 200704 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_1_2 : chk 2500 (551 * 100000) 1000000 10 208896 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_1_3 : chk 2500 (551 * 100000) 1000000 10 208896 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_2_0 : chk 2500 (551 * 100000) 1000000 10 217088 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_2_1 : chk 2500 (551 * 100000) 1000000 10 217088 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_2_2 : chk 2500 (551 * 100000) 1000000 10 225280 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_2_3 : chk 2500 (551 * 100000) 1000000 10 225280 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_3_0 : chk 2500 (551 * 100000) 1000000 10 217088 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_3_1 : chk 2500 (551 * 100000) 1000000 10 217088 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_3_2 : chk 2500 (551 * 100000) 1000000 10 225280 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_0_3_3 : chk 2500 (551 * 100000) 1000000 10 225280 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_0_0 : chk 2500 (551 * 100000) 1000000 10 200704 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_0_1 : chk 2500 (551 * 100000) 1000000 10 200704 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_0_2 : chk 2500 (551 * 100000) 1000000 10 208896 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_0_3 : chk 2500 (551 * 100000) 1000000 10 208896 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_1_0 : chk 2500 (551 * 100000) 1000000 10 200704 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_1_1 : chk 2500 (551 * 100000) 1000000 10 200704 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_1_2 : chk 2500 (551 * 100000) 1000000 10 208896 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_1_3 : chk 2500 (551 * 100000) 1000000 10 208896 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_2_0 : chk 2500 (551 * 100000) 1000000 10 217088 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_2_1 : chk 2500 (551 * 100000) 1000000 10 217088 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_2_2 : chk 2500 (551 * 100000) 1000000 10 225280 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_2_3 : chk 2500 (551 * 100000) 1000000 10 225280 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_3_0 : chk 2500 (551 * 100000) 1000000 10 217088 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_3_1 : chk 2500 (551 * 100000) 1000000 10 217088 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_3_2 : chk 2500 (551 * 100000) 1000000 10 225280 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_1_3_3 : chk 2500 (551 * 100000) 1000000 10 225280 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_0_0 : chk 2500 (551 * 100000) 1000000 10 233472 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_0_1 : chk 2500 (551 * 100000) 1000000 10 233472 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_0_2 : chk 2500 (551 * 100000) 1000000 10 241664 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_0_3 : chk 2500 (551 * 100000) 1000000 10 241664 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_1_0 : chk 2500 (551 * 100000) 1000000 10 233472 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_1_1 : chk 2500 (551 * 100000) 1000000 10 233472 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_1_2 : chk 2500 (551 * 100000) 1000000 10 241664 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_1_3 : chk 2500 (551 * 100000) 1000000 10 241664 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_2_0 : chk 2500 (551 * 100000) 1000000 10 249856 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_2_1 : chk 2500 (551 * 100000) 1000000 10 249856 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_2_2 : chk 2500 (551 * 100000) 1000000 10 258048 200704 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_2_3 : chk 2500 (551 * 100000) 1000000 10 258048 208896 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_3_0 : chk 2500 (551 * 100000) 1000000 10 249856 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_3_1 : chk 2500 (551 * 100000) 1000000 10 249856 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_3_2 : chk 2500 (551 * 100000) 1000000 10 258048 217088 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_2_3_3 : chk 2500 (551 * 100000) 1000000 10 258048 225280 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_0_0 : chk 2500 (551 * 100000) 1000000 10 233472 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_0_1 : chk 2500 (551 * 100000) 1000000 10 233472 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_0_2 : chk 2500 (551 * 100000) 1000000 10 241664 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_0_3 : chk 2500 (551 * 100000) 1000000 10 241664 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_1_0 : chk 2500 (551 * 100000) 1000000 10 233472 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_1_1 : chk 2500 (551 * 100000) 1000000 10 233472 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_1_2 : chk 2500 (551 * 100000) 1000000 10 241664 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_1_3 : chk 2500 (551 * 100000) 1000000 10 241664 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_2_0 : chk 2500 (551 * 100000) 1000000 10 249856 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_2_1 : chk 2500 (551 * 100000) 1000000 10 249856 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_2_2 : chk 2500 (551 * 100000) 1000000 10 258048 233472 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_2_3 : chk 2500 (551 * 100000) 1000000 10 258048 241664 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_3_0 : chk 2500 (551 * 100000) 1000000 10 249856 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_3_1 : chk 2500 (551 * 100000) 1000000 10 249856 258048 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_3_2 : chk 2500 (551 * 100000) 1000000 10 258048 249856 4096 5793 pts = true := by
  decide +kernel

theorem c_0_3_3_3_3 : chk 2500 (551 * 100000) 1000000 10 258048 258048 4096 5793 pts = true := by
  decide +kernel

theorem hq0 : chk 2500 (551 * 100000) 1000000 14 196608 196608 65536 92682 pts = true :=
  (chk_node (f := 13) (h := 32768) (r2 := 46341) (xl := 163840) (xr := 229376) (yl := 163840) (yr := 229376) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 12) (h := 16384) (r2 := 23171) (xl := 147456) (xr := 180224) (yl := 147456) (yr := 180224) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 139264) (xr := 155648) (yl := 139264) (yr := 155648) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 135168) (xr := 143360) (yl := 135168) (yr := 143360) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_0_0_0
    c_0_0_0_0_1
    c_0_0_0_0_2
    c_0_0_0_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 135168) (xr := 143360) (yl := 151552) (yr := 159744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_0_1_0
    c_0_0_0_1_1
    c_0_0_0_1_2
    c_0_0_0_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 151552) (xr := 159744) (yl := 135168) (yr := 143360) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_0_2_0
    c_0_0_0_2_1
    c_0_0_0_2_2
    c_0_0_0_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 151552) (xr := 159744) (yl := 151552) (yr := 159744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_0_3_0
    c_0_0_0_3_1
    c_0_0_0_3_2
    c_0_0_0_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 139264) (xr := 155648) (yl := 172032) (yr := 188416) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 135168) (xr := 143360) (yl := 167936) (yr := 176128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_1_0_0
    c_0_0_1_0_1
    c_0_0_1_0_2
    c_0_0_1_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 135168) (xr := 143360) (yl := 184320) (yr := 192512) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_1_1_0
    c_0_0_1_1_1
    c_0_0_1_1_2
    c_0_0_1_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 151552) (xr := 159744) (yl := 167936) (yr := 176128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_1_2_0
    c_0_0_1_2_1
    c_0_0_1_2_2
    c_0_0_1_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 151552) (xr := 159744) (yl := 184320) (yr := 192512) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_1_3_0
    c_0_0_1_3_1
    c_0_0_1_3_2
    c_0_0_1_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 172032) (xr := 188416) (yl := 139264) (yr := 155648) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 167936) (xr := 176128) (yl := 135168) (yr := 143360) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_2_0_0
    c_0_0_2_0_1
    c_0_0_2_0_2
    c_0_0_2_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 167936) (xr := 176128) (yl := 151552) (yr := 159744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_2_1_0
    c_0_0_2_1_1
    c_0_0_2_1_2
    c_0_0_2_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 184320) (xr := 192512) (yl := 135168) (yr := 143360) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_2_2_0
    c_0_0_2_2_1
    c_0_0_2_2_2
    c_0_0_2_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 184320) (xr := 192512) (yl := 151552) (yr := 159744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_2_3_0
    c_0_0_2_3_1
    c_0_0_2_3_2
    c_0_0_2_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 172032) (xr := 188416) (yl := 172032) (yr := 188416) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 167936) (xr := 176128) (yl := 167936) (yr := 176128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_3_0_0
    c_0_0_3_0_1
    c_0_0_3_0_2
    c_0_0_3_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 167936) (xr := 176128) (yl := 184320) (yr := 192512) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_3_1_0
    c_0_0_3_1_1
    c_0_0_3_1_2
    c_0_0_3_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 184320) (xr := 192512) (yl := 167936) (yr := 176128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_3_2_0
    c_0_0_3_2_1
    c_0_0_3_2_2
    c_0_0_3_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 184320) (xr := 192512) (yl := 184320) (yr := 192512) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_0_3_3_0
    c_0_0_3_3_1
    c_0_0_3_3_2
    c_0_0_3_3_3)))
    (chk_node (f := 12) (h := 16384) (r2 := 23171) (xl := 147456) (xr := 180224) (yl := 212992) (yr := 245760) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 139264) (xr := 155648) (yl := 204800) (yr := 221184) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 135168) (xr := 143360) (yl := 200704) (yr := 208896) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_0_0_0
    c_0_1_0_0_1
    c_0_1_0_0_2
    c_0_1_0_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 135168) (xr := 143360) (yl := 217088) (yr := 225280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_0_1_0
    c_0_1_0_1_1
    c_0_1_0_1_2
    c_0_1_0_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 151552) (xr := 159744) (yl := 200704) (yr := 208896) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_0_2_0
    c_0_1_0_2_1
    c_0_1_0_2_2
    c_0_1_0_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 151552) (xr := 159744) (yl := 217088) (yr := 225280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_0_3_0
    c_0_1_0_3_1
    c_0_1_0_3_2
    c_0_1_0_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 139264) (xr := 155648) (yl := 237568) (yr := 253952) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 135168) (xr := 143360) (yl := 233472) (yr := 241664) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_1_0_0
    c_0_1_1_0_1
    c_0_1_1_0_2
    c_0_1_1_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 135168) (xr := 143360) (yl := 249856) (yr := 258048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_1_1_0
    c_0_1_1_1_1
    c_0_1_1_1_2
    c_0_1_1_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 151552) (xr := 159744) (yl := 233472) (yr := 241664) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_1_2_0
    c_0_1_1_2_1
    c_0_1_1_2_2
    c_0_1_1_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 151552) (xr := 159744) (yl := 249856) (yr := 258048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_1_3_0
    c_0_1_1_3_1
    c_0_1_1_3_2
    c_0_1_1_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 172032) (xr := 188416) (yl := 204800) (yr := 221184) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 167936) (xr := 176128) (yl := 200704) (yr := 208896) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_2_0_0
    c_0_1_2_0_1
    c_0_1_2_0_2
    c_0_1_2_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 167936) (xr := 176128) (yl := 217088) (yr := 225280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_2_1_0
    c_0_1_2_1_1
    c_0_1_2_1_2
    c_0_1_2_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 184320) (xr := 192512) (yl := 200704) (yr := 208896) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_2_2_0
    c_0_1_2_2_1
    c_0_1_2_2_2
    c_0_1_2_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 184320) (xr := 192512) (yl := 217088) (yr := 225280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_2_3_0
    c_0_1_2_3_1
    c_0_1_2_3_2
    c_0_1_2_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 172032) (xr := 188416) (yl := 237568) (yr := 253952) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 167936) (xr := 176128) (yl := 233472) (yr := 241664) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_3_0_0
    c_0_1_3_0_1
    c_0_1_3_0_2
    c_0_1_3_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 167936) (xr := 176128) (yl := 249856) (yr := 258048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_3_1_0
    c_0_1_3_1_1
    c_0_1_3_1_2
    c_0_1_3_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 184320) (xr := 192512) (yl := 233472) (yr := 241664) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_3_2_0
    c_0_1_3_2_1
    c_0_1_3_2_2
    c_0_1_3_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 184320) (xr := 192512) (yl := 249856) (yr := 258048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_1_3_3_0
    c_0_1_3_3_1
    c_0_1_3_3_2
    c_0_1_3_3_3)))
    (chk_node (f := 12) (h := 16384) (r2 := 23171) (xl := 212992) (xr := 245760) (yl := 147456) (yr := 180224) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 204800) (xr := 221184) (yl := 139264) (yr := 155648) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 200704) (xr := 208896) (yl := 135168) (yr := 143360) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_0_0_0
    c_0_2_0_0_1
    c_0_2_0_0_2
    c_0_2_0_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 200704) (xr := 208896) (yl := 151552) (yr := 159744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_0_1_0
    c_0_2_0_1_1
    c_0_2_0_1_2
    c_0_2_0_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 217088) (xr := 225280) (yl := 135168) (yr := 143360) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_0_2_0
    c_0_2_0_2_1
    c_0_2_0_2_2
    c_0_2_0_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 217088) (xr := 225280) (yl := 151552) (yr := 159744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_0_3_0
    c_0_2_0_3_1
    c_0_2_0_3_2
    c_0_2_0_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 204800) (xr := 221184) (yl := 172032) (yr := 188416) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 200704) (xr := 208896) (yl := 167936) (yr := 176128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_1_0_0
    c_0_2_1_0_1
    c_0_2_1_0_2
    c_0_2_1_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 200704) (xr := 208896) (yl := 184320) (yr := 192512) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_1_1_0
    c_0_2_1_1_1
    c_0_2_1_1_2
    c_0_2_1_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 217088) (xr := 225280) (yl := 167936) (yr := 176128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_1_2_0
    c_0_2_1_2_1
    c_0_2_1_2_2
    c_0_2_1_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 217088) (xr := 225280) (yl := 184320) (yr := 192512) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_1_3_0
    c_0_2_1_3_1
    c_0_2_1_3_2
    c_0_2_1_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 237568) (xr := 253952) (yl := 139264) (yr := 155648) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 233472) (xr := 241664) (yl := 135168) (yr := 143360) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_2_0_0
    c_0_2_2_0_1
    c_0_2_2_0_2
    c_0_2_2_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 233472) (xr := 241664) (yl := 151552) (yr := 159744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_2_1_0
    c_0_2_2_1_1
    c_0_2_2_1_2
    c_0_2_2_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 249856) (xr := 258048) (yl := 135168) (yr := 143360) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_2_2_0
    c_0_2_2_2_1
    c_0_2_2_2_2
    c_0_2_2_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 249856) (xr := 258048) (yl := 151552) (yr := 159744) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_2_3_0
    c_0_2_2_3_1
    c_0_2_2_3_2
    c_0_2_2_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 237568) (xr := 253952) (yl := 172032) (yr := 188416) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 233472) (xr := 241664) (yl := 167936) (yr := 176128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_3_0_0
    c_0_2_3_0_1
    c_0_2_3_0_2
    c_0_2_3_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 233472) (xr := 241664) (yl := 184320) (yr := 192512) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_3_1_0
    c_0_2_3_1_1
    c_0_2_3_1_2
    c_0_2_3_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 249856) (xr := 258048) (yl := 167936) (yr := 176128) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_3_2_0
    c_0_2_3_2_1
    c_0_2_3_2_2
    c_0_2_3_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 249856) (xr := 258048) (yl := 184320) (yr := 192512) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_2_3_3_0
    c_0_2_3_3_1
    c_0_2_3_3_2
    c_0_2_3_3_3)))
    (chk_node (f := 12) (h := 16384) (r2 := 23171) (xl := 212992) (xr := 245760) (yl := 212992) (yr := 245760) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 204800) (xr := 221184) (yl := 204800) (yr := 221184) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 200704) (xr := 208896) (yl := 200704) (yr := 208896) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_0_0_0
    c_0_3_0_0_1
    c_0_3_0_0_2
    c_0_3_0_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 200704) (xr := 208896) (yl := 217088) (yr := 225280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_0_1_0
    c_0_3_0_1_1
    c_0_3_0_1_2
    c_0_3_0_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 217088) (xr := 225280) (yl := 200704) (yr := 208896) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_0_2_0
    c_0_3_0_2_1
    c_0_3_0_2_2
    c_0_3_0_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 217088) (xr := 225280) (yl := 217088) (yr := 225280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_0_3_0
    c_0_3_0_3_1
    c_0_3_0_3_2
    c_0_3_0_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 204800) (xr := 221184) (yl := 237568) (yr := 253952) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 200704) (xr := 208896) (yl := 233472) (yr := 241664) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_1_0_0
    c_0_3_1_0_1
    c_0_3_1_0_2
    c_0_3_1_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 200704) (xr := 208896) (yl := 249856) (yr := 258048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_1_1_0
    c_0_3_1_1_1
    c_0_3_1_1_2
    c_0_3_1_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 217088) (xr := 225280) (yl := 233472) (yr := 241664) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_1_2_0
    c_0_3_1_2_1
    c_0_3_1_2_2
    c_0_3_1_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 217088) (xr := 225280) (yl := 249856) (yr := 258048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_1_3_0
    c_0_3_1_3_1
    c_0_3_1_3_2
    c_0_3_1_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 237568) (xr := 253952) (yl := 204800) (yr := 221184) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 233472) (xr := 241664) (yl := 200704) (yr := 208896) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_2_0_0
    c_0_3_2_0_1
    c_0_3_2_0_2
    c_0_3_2_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 233472) (xr := 241664) (yl := 217088) (yr := 225280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_2_1_0
    c_0_3_2_1_1
    c_0_3_2_1_2
    c_0_3_2_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 249856) (xr := 258048) (yl := 200704) (yr := 208896) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_2_2_0
    c_0_3_2_2_1
    c_0_3_2_2_2
    c_0_3_2_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 249856) (xr := 258048) (yl := 217088) (yr := 225280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_2_3_0
    c_0_3_2_3_1
    c_0_3_2_3_2
    c_0_3_2_3_3))
    (chk_node (f := 11) (h := 8192) (r2 := 11586) (xl := 237568) (xr := 253952) (yl := 237568) (yr := 253952) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 233472) (xr := 241664) (yl := 233472) (yr := 241664) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_3_0_0
    c_0_3_3_0_1
    c_0_3_3_0_2
    c_0_3_3_0_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 233472) (xr := 241664) (yl := 249856) (yr := 258048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_3_1_0
    c_0_3_3_1_1
    c_0_3_3_1_2
    c_0_3_3_1_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 249856) (xr := 258048) (yl := 233472) (yr := 241664) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_3_2_0
    c_0_3_3_2_1
    c_0_3_3_2_2
    c_0_3_3_2_3)
    (chk_node (f := 10) (h := 4096) (r2 := 5793) (xl := 249856) (xr := 258048) (yl := 249856) (yr := 258048) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    c_0_3_3_3_0
    c_0_3_3_3_1
    c_0_3_3_3_2
    c_0_3_3_3_3))))

end LeapsInBounds.Proofs.DiskCoveringWeights25b
