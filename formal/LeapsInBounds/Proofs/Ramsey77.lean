import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.Ramsey513
import LeapsInBounds.Proofs.Ramsey77.Chain

/-!
# LeapsInBounds.Proofs.Ramsey77 — `R(7, 7) ≥ 205`, `R(8, 13) ≥ 817` and `R(8, 14) ≥ 817`

1. Proves `LeapsInBounds.Ramsey.LowerBound 7 7 205` for the 204-vertex graph of
   `ramsey-7-7-lower-205.g6` (Mathon's graph from two copies of the Paley graph `P(101)`):
   neither it nor its complement has a `K_7`. Both searches run in the Lean kernel with the
   greedy-coloring checker `checkAuto4` of `Ramsey513.Core`, split into kernel checks of bounded
   size (`Ramsey77.Chunks*`, joined in `Ramsey77.Chain`).

2. Applies Theorem 9 of Xu, Xie, Exoo and Radziszowski (*Electron. J. Combin.* 11 (2004), #R35),
   `R(2k - 1, l) ≥ 4 R(k, l - 1) - 3`, as formalized in `Ramsey513`, with `k = 7, l = 8`:
   `R(13, 8) ≥ 817`, so `R(8, 13) ≥ 817`, and so `R(8, 14) ≥ 817`.
-/

namespace LeapsInBounds.Proofs.Ramsey77

open LeapsInBounds.Proofs.Ramsey513
open LeapsInBounds.Proofs.RamseyTwin

/-- Red adjacency (the non-edges of the graph6 file) on the 204 vertices. -/
def adj (u v : Fin 204) : Bool := (R u.val).testBit v.val

theorem adj_symm_irr : IsSymmIrr 204 adj :=
  ⟨fun u => R_irr u.val (by omega), fun u v => R_symm u.val v.val (by omega) (by omega)⟩

theorem full_testBit : ∀ v : Fin 204, full.testBit v.val = true := by decide +kernel

theorem no_red_K7 : ¬ HasMonoClique 204 7 adj true := by
  rintro ⟨f, hinj, hadj⟩
  exact noCliqueR (fun i => (f i).val) (fun i => full_testBit (f i))
    (fun i j hij he => hinj i j hij (Fin.ext he)) (fun i j hij => hadj i j hij)

theorem no_blue_K7 : ¬ HasMonoClique 204 7 adj false := by
  rintro ⟨f, hinj, hadj⟩
  exact noCliqueB (fun i => (f i).val) (fun i => full_testBit (f i))
    (fun i j hij he => hinj i j hij (Fin.ext he))
    (fun i j hij => R_or_B (f i).val (f j).val (f i).isLt (f j).isLt
      (fun he => hinj i j hij (Fin.ext he)) (hadj i j hij))

/-- `R(7, 7) ≥ 205`. -/
theorem lower_7_7 : LeapsInBounds.Ramsey.LowerBound 7 7 205 :=
  lowerBound_of_ramsey adj adj_symm_irr no_red_K7 no_blue_K7

/-- `R(8, 13) ≥ 817`, from Theorem 9 with `k = 7, l = 8`. -/
theorem lower_8_13 : LeapsInBounds.Ramsey.LowerBound 8 13 817 := by
  obtain ⟨G, hr, hs⟩ := xu_xie_exoo_radziszowski_thm9 7 8 204 (by omega) (by omega) lower_7_7
  exact ⟨Gᶜ, hs, by simpa using hr⟩

/-- `R(8, 14) ≥ 817`: a graph with no independent set of size 13 has none of size 14. -/
theorem lower_8_14 : LeapsInBounds.Ramsey.LowerBound 8 14 817 := by
  obtain ⟨G, hr, hs⟩ := lower_8_13
  exact ⟨G, hr, hs.mono (by omega)⟩

end LeapsInBounds.Proofs.Ramsey77
