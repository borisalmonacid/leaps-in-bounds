import LeapsInBounds.Proofs.RamseyHept
import LeapsInBounds.Proofs.Ramsey77

/-!
# R(8,14) ≥ 835

J. A. Liu's heptagon gluing (`RamseyHept.lowerBound_hept`) with `k = 6`, `a = 6`, applied to the
(7,7;204)-graph of `Ramsey77` and its red 6-clique `{0, 2, 10, 12, 44, 181}`:
`4 · 204 + 3 · 6 = 834` vertices with no `K_8` and no independent set of size 14.
-/

namespace LeapsInBounds.Proofs.Ramsey814

open LeapsInBounds.Proofs.RamseyTwin LeapsInBounds.Proofs.Ramsey77

def Q : Fin 6 → Fin 204 := ![0, 2, 10, 12, 44, 181]

theorem hQ : Function.Injective Q := by decide

theorem hQc : ∀ i j, i ≠ j → adj (Q i) (Q j) = true := by decide +kernel

/-- `R(8, 14) ≥ 835`. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 8 14 835 :=
  RamseyHept.lowerBound_hept (k := 6) (a := 6) adj Q (by omega) adj_symm_irr no_red_K7 no_blue_K7
    hQ hQc

end LeapsInBounds.Proofs.Ramsey814
