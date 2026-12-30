import LeapsInBounds.Proofs.DiskCoveringWeights23bQ0
import LeapsInBounds.Proofs.DiskCoveringWeights23bQ1
import LeapsInBounds.Proofs.DiskCoveringWeights23bQ2
import LeapsInBounds.Proofs.DiskCoveringWeights23bQ3

/-!
# r(23) ≥ 144/625

A weighted obstruction (see `DiskCoveringWeights`): 1294 points of the unit
disk at scale 100000 (offset 262144), with integer weights of total 23474912 > 23 * 1000000,
such that every disk of radius 144/625 holds weight at most 1000000. The squares of
centers are split into 1024 cells in four files, each cell checked by the kernel.
The weights come from a linear program.
-/

namespace LeapsInBounds.Proofs.DiskCoveringWeights23b

open LeapsInBounds.Proofs.DiskCoveringWeights

theorem hcheck : chk 625 (144 * 100000) 1000000 15 262144 262144 131072 185364 pts = true :=
  (chk_node (f := 14) (h := 65536) (r2 := 92682) (xl := 196608) (xr := 327680) (yl := 196608) (yr := 327680) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hq0
    hq1
    hq2
    hq3)

theorem lower : DiskCovering.RadicalLowerBound 23 [(144, 1)] 625 :=
  lower_of_weights (n := 23) (SC := 100000) (O := 262144) (p := 144) (q := 625) (D := 1000000)
    (by decide) (by decide) pts 15 131072 185364 (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) hcheck

end LeapsInBounds.Proofs.DiskCoveringWeights23b
