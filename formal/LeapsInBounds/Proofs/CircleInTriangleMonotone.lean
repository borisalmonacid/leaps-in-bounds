import LeapsInBounds.Statements.CircleInTriangle
import LeapsInBounds.Proofs.CircleInTriangleSeventeen

/-!
Lower bounds for 18 and 19 disks in an equilateral triangle, carried over from
the sharp bound for 17 disks (`T17.lower`). Dropping disks from a packing leaves
a packing in the same triangle, so `s(n)` is nondecreasing in `n`, and
`s(18) ≥ s(17) = 6 + 4√3` and `s(19) ≥ 6 + 4√3`. Both improve the bounds from
Oler's inequality, `-3 + 2√3 + √145 ≈ 12.506` and `-3 + 2√3 + √153 ≈ 12.833`.
-/

namespace LeapsInBounds.CircleInTriangle.Monotone

open LeapsInBounds.CircleInTriangle

/-- A lower bound for `m` disks is also one for any `n ≥ m` disks: keep the
first `m` centers of a packing of `n`. -/
theorem lowerBound_mono {m n : ℕ} (h : m ≤ n) {a : ℝ} (hl : LowerBound m a) :
    LowerBound n a := by
  intro s c hc
  obtain ⟨h0, hin, hdisj⟩ := hc
  refine hl s (c ∘ Fin.castLE h) ⟨h0, fun i => hin _, fun i j hij => hdisj _ _ ?_⟩
  exact fun e => hij (Fin.castLE_injective h e)

/-- `s(18) ≥ 6 + 4√3`. -/
theorem lower18 : RadicalLowerBound 18 [(6, 1), (4, 3)] 1 :=
  lowerBound_mono (by norm_num) T17.lower

/-- `s(19) ≥ 6 + 4√3`. -/
theorem lower19 : RadicalLowerBound 19 [(6, 1), (4, 3)] 1 :=
  lowerBound_mono (by norm_num) T17.lower

end LeapsInBounds.CircleInTriangle.Monotone
