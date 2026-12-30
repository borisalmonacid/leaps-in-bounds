import LeapsInBounds.Proofs.DiskCoveringWeights25bQ0
import LeapsInBounds.Proofs.DiskCoveringWeights25bQ1
import LeapsInBounds.Proofs.DiskCoveringWeights25bQ2
import LeapsInBounds.Proofs.DiskCoveringWeights25bQ3

/-!
# r(25) ≥ 551/2500

A weighted obstruction (see `DiskCoveringWeights`): 1164 points of the unit
disk at scale 100000 (offset 262144), with integer weights of total 25545592 > 25 * 1000000,
such that every disk of radius 551/2500 holds weight at most 1000000. The squares of
centers are split into 1024 cells in four files, each cell checked by the kernel.
The weights come from a linear program.
-/

namespace LeapsInBounds.Proofs.DiskCoveringWeights25b

open LeapsInBounds.Proofs.DiskCoveringWeights

theorem hcheck : chk 2500 (551 * 100000) 1000000 15 262144 262144 131072 185364 pts = true :=
  (chk_node (f := 14) (h := 65536) (r2 := 92682) (xl := 196608) (xr := 327680) (yl := 196608) (yr := 327680) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hq0
    hq1
    hq2
    hq3)

theorem lower : DiskCovering.RadicalLowerBound 25 [(551, 1)] 2500 :=
  lower_of_weights (n := 25) (SC := 100000) (O := 262144) (p := 551) (q := 2500) (D := 1000000)
    (by decide) (by decide) pts 15 131072 185364 (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) hcheck

end LeapsInBounds.Proofs.DiskCoveringWeights25b
