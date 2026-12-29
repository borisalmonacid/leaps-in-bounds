import LeapsInBounds.Statements.FiniteUnions
import LeapsInBounds.Proofs.MulticolorRamseyRecurrence
import Mathlib.Tactic

/-!
# FU_2(k) ≤ R_k(3) - 1

Let `c` color the subsets of `Fin n` with `k` colors, where `R_k(3) ≤ n + 1`.
Color each edge `a < b` of `K_{n+1}` by the color of the interval
`{x | a ≤ x < b}` of `Fin n`. Some triangle `a < b < d` has one color, and
the intervals `[a, b)` and `[b, d)` are disjoint and nonempty, with union
`[a, d)`, so they are two subsets whose unions all have one color.

With the bounds `R_k(3) ≤ 3, 6, 66, 327` for `k = 1, 2, 4, 5` from
`MulticolorRamseyRecurrence`, this gives `FU_2(1) ≤ 2`, `FU_2(2) ≤ 5`,
`FU_2(4) ≤ 65` and `FU_2(5) ≤ 326`.
-/

namespace LeapsInBounds.Proofs.FiniteUnionsFromRamsey

open LeapsInBounds

/-- The elements `x` of `Fin n` with `i ≤ x < j`. -/
def seg (n i j : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => i ≤ x.val ∧ x.val < j

/-- Three points `a < b < d ≤ n` whose intervals all have one color give two
subsets whose unions all have that color. -/
theorem mono_of_chain {k n : ℕ} (c : Finset (Fin n) → Fin k) (col : Fin k) {a b d : ℕ}
    (hab : a < b) (hbd : b < d) (hd : d ≤ n)
    (h1 : c (seg n a b) = col) (h2 : c (seg n b d) = col) (h3 : c (seg n a d) = col) :
    FiniteUnions.HasMonoUnions 2 k n c := by
  refine ⟨![seg n a b, seg n b d], ?_, ?_, col, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨⟨a, by omega⟩, by simp [seg]; omega⟩
    · exact ⟨⟨b, by omega⟩, by simp [seg]; omega⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> rw [Finset.disjoint_left] <;>
      intro x hx hy <;> simp [seg] at hx hy <;> omega
  · intro I hI
    have hI' : I = {0} ∨ I = {1} ∨ I = {0, 1} := by revert I; decide
    rcases hI' with rfl | rfl | rfl
    · simpa using h1
    · simpa using h2
    · have : ({0, 1} : Finset (Fin 2)).biUnion ![seg n a b, seg n b d] = seg n a d := by
        ext x; simp [seg]; omega
      rw [this]; exact h3

/-- `R_k(3) ≤ n + 1` implies `FU_2(k) ≤ n`. -/
theorem of_ramsey {k n : ℕ} (h : MulticolorRamsey.UpperBound k (n + 1)) :
    FiniteUnions.UpperBound 2 k n := by
  intro c
  obtain ⟨a, b, d, hab, hbd, h1, h2⟩ :=
    h fun i j => c (seg n i.val j.val)
  have hab' : a.val < b.val := hab
  have hbd' : b.val < d.val := hbd
  exact mono_of_chain c _ hab' hbd' (by omega) rfl h2.symm h1.symm

/-- `FU_2(1) ≤ 2`. -/
theorem upper_1_2 : FiniteUnions.UpperBound 2 1 2 :=
  of_ramsey MulticolorRamseyRecurrence.upper_1_3

/-- `FU_2(2) ≤ 5`. -/
theorem upper_2_5 : FiniteUnions.UpperBound 2 2 5 :=
  of_ramsey MulticolorRamseyRecurrence.upper_2_6

/-- `FU_2(4) ≤ 65`. -/
theorem upper_4_65 : FiniteUnions.UpperBound 2 4 65 :=
  of_ramsey MulticolorRamseyRecurrence.upper_4_66

/-- `FU_2(5) ≤ 326`. -/
theorem upper_5_326 : FiniteUnions.UpperBound 2 5 326 :=
  of_ramsey MulticolorRamseyRecurrence.upper_5_327

end LeapsInBounds.Proofs.FiniteUnionsFromRamsey
