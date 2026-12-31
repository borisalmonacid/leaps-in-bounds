import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.Ramsey513
import LeapsInBounds.Proofs.Ramsey78.Chain

/-!
# LeapsInBounds.Proofs.Ramsey78 — `R(7, 8) ≥ 219` and `R(8, 15) ≥ 873`

1. Proves `LeapsInBounds.Ramsey.LowerBound 8 7 219` for the 218-vertex graph of
   `ramsey-7-8-lower-219.g6` (M. Tatarević's `g78.218`): its complement has no `K_8` and the
   graph itself has no `K_7`. Both searches run in the Lean kernel with the greedy-coloring
   checker `checkAuto4` of `Ramsey513.Core`, split into kernel checks of bounded size
   (`Ramsey78.Chunks*`, joined in `Ramsey78.Chain`).

2. Applies Theorem 9 of Xu, Xie, Exoo and Radziszowski (*Electron. J. Combin.* 11 (2004), #R35),
   `R(2k - 1, l) ≥ 4 R(k, l - 1) - 3`, as formalized in `Ramsey513`, with `k = 8, l = 8`:
   `R(15, 8) ≥ 873`, so `R(8, 15) ≥ 873`.
-/

namespace LeapsInBounds.Proofs.Ramsey78

open LeapsInBounds.Proofs.Ramsey513
open LeapsInBounds.Proofs.RamseyTwin

/-- Red adjacency (the non-edges of the graph6 file) on the 218 vertices. -/
def adj (u v : Fin 218) : Bool := (R u.val).testBit v.val

theorem adj_symm_irr : IsSymmIrr 218 adj :=
  ⟨fun u => R_irr u.val (by omega), fun u v => R_symm u.val v.val (by omega) (by omega)⟩

theorem full_testBit : ∀ v : Fin 218, full.testBit v.val = true := by decide +kernel

theorem no_red_K8 : ¬ HasMonoClique 218 8 adj true := by
  rintro ⟨f, hinj, hadj⟩
  exact noCliqueR (fun i => (f i).val) (fun i => full_testBit (f i))
    (fun i j hij he => hinj i j hij (Fin.ext he)) (fun i j hij => hadj i j hij)

theorem no_blue_K7 : ¬ HasMonoClique 218 7 adj false := by
  rintro ⟨f, hinj, hadj⟩
  exact noCliqueB (fun i => (f i).val) (fun i => full_testBit (f i))
    (fun i j hij he => hinj i j hij (Fin.ext he))
    (fun i j hij => R_or_B (f i).val (f j).val (f i).isLt (f j).isLt
      (fun he => hinj i j hij (Fin.ext he)) (hadj i j hij))

/-- `R(8, 7) ≥ 219`. -/
theorem lower_8_7 : LeapsInBounds.Ramsey.LowerBound 8 7 219 :=
  lowerBound_of_ramsey adj adj_symm_irr no_red_K8 no_blue_K7

theorem lowerBound_swap {r s n : Nat} (h : LeapsInBounds.Ramsey.LowerBound r s n) :
    LeapsInBounds.Ramsey.LowerBound s r n := by
  obtain ⟨G, hr, hs⟩ := h
  exact ⟨Gᶜ, hs, by simpa using hr⟩

/-- `R(7, 8) ≥ 219`. -/
theorem lower_7_8 : LeapsInBounds.Ramsey.LowerBound 7 8 219 := lowerBound_swap lower_8_7

/-- `R(8, 15) ≥ 873`, from Theorem 9 with `k = 8, l = 8`. -/
theorem lower_8_15 : LeapsInBounds.Ramsey.LowerBound 8 15 873 :=
  lowerBound_swap (xu_xie_exoo_radziszowski_thm9 8 8 218 (by omega) (by omega) lower_8_7)

end LeapsInBounds.Proofs.Ramsey78
