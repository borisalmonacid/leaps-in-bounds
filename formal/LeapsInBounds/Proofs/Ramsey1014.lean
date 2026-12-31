import LeapsInBounds.Proofs.RamseyHept
import LeapsInBounds.Proofs.Ramsey79

/-!
# R(10,14) ≥ 1029

J. A. Liu's heptagon gluing (`RamseyHept.lowerBound_hept`) with `k = 8`, `a = 6`, applied to the
complement of Kuznetsov's (7,9;251) circulant of `Ramsey79` (no `K_9`, no independent 7-set) and its
8-clique `{0, 1, 2, 3, 79, 80, 81, 82}`: `4 · 251 + 3 · 8 = 1028` vertices with no `K_10` and no
independent set of size 14.
-/

namespace LeapsInBounds.Proofs.Ramsey1014

open LeapsInBounds.Proofs.RamseyTwin LeapsInBounds.Proofs.RamseyCirc LeapsInBounds.Proofs.Ramsey79
open LeapsInBounds.Proofs.RamseyHept

/-- The complement of the circulant: red where the circulant is blue. -/
def H : Fin 251 → Fin 251 → Bool := swapAdj (circ 251 c)

theorem H_symmIrr : IsSymmIrr 251 H :=
  swap_symmIrr (symm_irr c modFacts (by decide +kernel) (hs_of c (by decide +kernel)))

theorem H_red : ¬ HasMonoClique 251 9 H true := swap_noMono no_blue
theorem H_blue : ¬ HasMonoClique 251 7 H false := swap_noMono no_red

def Q : Fin 8 → Fin 251 := ![0, 1, 2, 3, 79, 80, 81, 82]

theorem hQ : Function.Injective Q := by decide

theorem hQc : ∀ i j, i ≠ j → H (Q i) (Q j) = true := by decide +kernel

/-- `R(10, 14) ≥ 1029`. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 10 14 1029 :=
  lowerBound_hept (k := 8) (a := 6) H Q (by omega) H_symmIrr H_red H_blue hQ hQc

end LeapsInBounds.Proofs.Ramsey1014
