import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.Ramsey513
import LeapsInBounds.Proofs.Ramsey512.Cayley
import LeapsInBounds.Proofs.Ramsey512.Chain

/-!
# LeapsInBounds.Proofs.Ramsey512 — `R(5, 12) ≥ 225` and `R(9, 13) ≥ 897`

1. Proves `LeapsInBounds.Ramsey.LowerBound 5 12 225` for the 224-vertex graph of
   `ramsey-5-12-lower-225.g6` (J. A. Liu's Cayley graph on `Z16 × Z2 × Z7`): it has no `K_5`
   and its complement has no `K_12`. Translations are automorphisms (`Ramsey512.Cayley`), so it
   is enough that the neighborhoods of vertex `0` have no `K_4` and no independent set of size
   11. Both run in the Lean kernel with the greedy-coloring checker `checkAuto4` of
   `Ramsey513.Core`, split into kernel checks of bounded size (`Ramsey512.Chunks*`, joined in
   `Ramsey512.Chain`).

2. Applies Theorem 9 of Xu, Xie, Exoo and Radziszowski (*Electron. J. Combin.* 11 (2004), #R35),
   `R(2k - 1, l) ≥ 4 R(k, l - 1) - 3`, as formalized in `Ramsey513`, with `k = 5, l = 13`:
   `R(9, 13) ≥ 4 · 225 - 3 = 897`.
-/

namespace LeapsInBounds.Proofs.Ramsey512

open LeapsInBounds.Proofs.Ramsey513
open LeapsInBounds.Proofs.RamseyTwin

/-- Red adjacency (the edges of the graph6 file) on the 224 vertices. -/
def adj (u v : Fin 224) : Bool := (R u.val).testBit v.val

theorem adj_symm_irr : IsSymmIrr 224 adj :=
  ⟨fun u => R_irr u.val (by omega), fun u v => R_symm u.val v.val (by omega) (by omega)⟩

theorem no_red_K5 : ¬ HasMonoClique 224 5 adj true := by
  rintro ⟨f, hinj, hadj⟩
  exact reduce rowR4 cayR 4 noCliqueR (fun i => (f i).val) (fun i => (f i).isLt)
    (fun i j hij he => hinj i j hij (Fin.ext he)) (fun i j hij => hadj i j hij)

theorem no_blue_K12 : ¬ HasMonoClique 224 12 adj false := by
  rintro ⟨f, hinj, hadj⟩
  exact reduce rowB4 cayB 11 noCliqueB (fun i => (f i).val) (fun i => (f i).isLt)
    (fun i j hij he => hinj i j hij (Fin.ext he))
    (fun i j hij => R_or_B (f i).val (f j).val (f i).isLt (f j).isLt
      (fun he => hinj i j hij (Fin.ext he)) (hadj i j hij))

/-- `R(5, 12) ≥ 225`. -/
theorem lower_5_12 : LeapsInBounds.Ramsey.LowerBound 5 12 225 :=
  lowerBound_of_ramsey adj adj_symm_irr no_red_K5 no_blue_K12

/-- `R(9, 13) ≥ 897`, from Theorem 9 with `k = 5, l = 13`. -/
theorem lower_9_13 : LeapsInBounds.Ramsey.LowerBound 9 13 897 :=
  xu_xie_exoo_radziszowski_thm9 5 13 224 (by omega) (by omega) lower_5_12

end LeapsInBounds.Proofs.Ramsey512
