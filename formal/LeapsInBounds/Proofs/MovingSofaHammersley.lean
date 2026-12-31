import LeapsInBounds.Statements.MovingSofa
import Mathlib

/-!
# A moving sofa of area at least 2.2074 (Hammersley's construction)

Hammersley's sofa with inner radius `r = 7/11` (his choice `2/π` is slightly better):
the points `(x, y)` with `|x| ≤ r + 1` and `g x ≤ y ≤ h x`, where `g x = √(r² - x²)` (zero for
`|x| ≥ r`) and `h x = √(1 - (max (|x| - r) 0)²)`. It is a rectangle `[-r, r] × [0, 1]` with a
half-disk of radius `r` removed from its bottom edge, and a quarter-disk of radius 1 on each
side. Its area is `2r + π/2 - πr²/2 = 14/11 + 36π/121 > 2.2074`.

It moves around the corner as follows. It is first translated right, then turned clockwise
through `φ ∈ [0, π/2]` while the corner of the hallway runs along the removed half-disk
(rotation by `-φ` followed by translation by `-r (cos φ, sin φ)`), and then translated down.
In the frame of the sofa a point `(x, y)` goes to `X = C(x - r) + S y`, `Y = -S(x + r) + C y`
with `C = cos φ` and `S = sin φ`; the elementary inequalities in `hall_of_mem` show that it
stays in the hallway.

The proof was written by an AI agent (Claude Opus 5.5).
-/

namespace LeapsInBounds.Proofs.MovingSofaHammersley

open Real MeasureTheory Set LeapsInBounds.MovingSofa

/-- The inner radius. -/
noncomputable def r : ℝ := 7 / 11

/-- The lower edge of the sofa. -/
noncomputable def g (x : ℝ) : ℝ := √(r ^ 2 - x ^ 2)

/-- The upper edge of the sofa. -/
noncomputable def h (x : ℝ) : ℝ := √(1 - (max (|x| - r) 0) ^ 2)

/-- The map filling the region between the edges. -/
noncomputable def F (q : ℝ × ℝ) : Plane := !₂[q.1, g q.1 + q.2 * (h q.1 - g q.1)]

/-- Hammersley's sofa. -/
noncomputable def sofa : Set Plane := F '' (Icc (-r - 1) (r + 1) ×ˢ Icc 0 1)

lemma r_pos : 0 < r := by norm_num [r]
lemma r_lt_one : r < 1 := by norm_num [r]

lemma g_nonneg (x : ℝ) : 0 ≤ g x := Real.sqrt_nonneg _

lemma g_le_h {x : ℝ} (hx : |x| ≤ r + 1) : g x ≤ h x := by
  apply Real.sqrt_le_sqrt
  have hr := r_lt_one
  have hr0 := r_pos
  have habs := sq_abs x
  rcases le_total (|x| - r) 0 with hc | hc
  · rw [max_eq_right hc]; nlinarith [sq_nonneg x]
  · rw [max_eq_left hc]; nlinarith [abs_nonneg x]

/-- The facts about a point of the sofa used to keep it in the hallway. -/
lemma facts {x y : ℝ} (hx : |x| ≤ r + 1) (hy0 : g x ≤ y) (hy1 : y ≤ h x) :
    0 ≤ y ∧ y ≤ 1 ∧ r ^ 2 - x ^ 2 ≤ y ^ 2 ∧ y ^ 2 + (max (|x| - r) 0) ^ 2 ≤ 1 := by
  have hy : 0 ≤ y := (g_nonneg x).trans hy0
  have hm1 : (max (|x| - r) 0) ^ 2 ≤ 1 := by
    have : max (|x| - r) 0 ≤ 1 := max_le (by linarith) zero_le_one
    nlinarith [le_max_right (|x| - r) 0]
  have hyh : y ^ 2 ≤ 1 - (max (|x| - r) 0) ^ 2 := by
    exact (Real.le_sqrt hy (by linarith)).mp hy1
  refine ⟨hy, by nlinarith [sq_nonneg (max (|x| - r) 0)], ?_, by linarith⟩
  rcases le_total (r ^ 2 - x ^ 2) 0 with hc | hc
  · nlinarith [sq_nonneg y]
  · have := Real.sq_sqrt hc
    have h2 : g x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (g_nonneg x) hy0 2
    unfold g at h2
    linarith

/-- The image of a point of the sofa at stage `(C, S, s₁, s₂)` is in the hallway. -/
lemma hall_of_mem {x y C S s₁ s₂ : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) (hCS : C ^ 2 + S ^ 2 = 1)
    (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (h₁S : s₁ * S = 0) (h₂C : s₂ * C = 0)
    (hx : |x| ≤ r + 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hg : r ^ 2 - x ^ 2 ≤ y ^ 2)
    (hh : y ^ 2 + (max (|x| - r) 0) ^ 2 ≤ 1) :
    let X := C * x + S * y - r * C - s₁
    let Y := -S * x + C * y - r * S - s₂
    (X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1) ∨ (0 ≤ X ∧ X ≤ 1 ∧ Y ≤ 1) := by
  intro X Y
  have hr0 := r_pos
  have hr1 := r_lt_one
  have hC1 : C ≤ 1 := by nlinarith
  have hS1 : S ≤ 1 := by nlinarith
  -- If `s₁ > 0` then `S = 0`, `C = 1` and `s₂ = 0`; symmetrically for `s₂ > 0`.
  have case1 : 0 < s₁ → S = 0 ∧ C = 1 ∧ s₂ = 0 := by
    intro hs
    have hS0 : S = 0 := by
      rcases mul_eq_zero.mp h₁S with h | h
      · linarith
      · exact h
    have hC1' : C = 1 := by nlinarith
    refine ⟨hS0, hC1', ?_⟩
    rw [hC1', mul_one] at h₂C; exact h₂C
  have case2 : 0 < s₂ → C = 0 ∧ S = 1 ∧ s₁ = 0 := by
    intro hs
    have hC0 : C = 0 := by
      rcases mul_eq_zero.mp h₂C with h | h
      · linarith
      · exact h
    have hS1' : S = 1 := by nlinarith
    refine ⟨hC0, hS1', ?_⟩
    rw [hS1', mul_one] at h₁S; exact h₁S
  rcases lt_or_eq_of_le h₁ with hs1 | hs1
  · obtain ⟨hS0, hC1', hs2⟩ := case1 hs1
    left
    simp only [X, Y, hS0, hC1', hs2]
    refine ⟨?_, by linarith, by linarith⟩
    have := (abs_le.mp hx).2
    linarith
  rcases lt_or_eq_of_le h₂ with hs2 | hs2
  · obtain ⟨hC0, hS1', -⟩ := case2 hs2
    right
    simp only [X, Y, hC0, hS1', ← hs1]
    refine ⟨by linarith, by linarith, ?_⟩
    have := (abs_le.mp hx).1
    linarith
  -- The main case, `s₁ = s₂ = 0`.
  simp only [X, Y, ← hs1, ← hs2, sub_zero]
  rcases le_or_gt r x with hxr | hxr
  · -- Right quarter-disk: `(x - r)² + y² ≤ 1`.
    have hm : max (|x| - r) 0 = x - r := by
      rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
    rw [hm] at hh
    right
    refine ⟨by nlinarith, ?_, by nlinarith⟩
    nlinarith [sq_nonneg (C * y - S * (x - r)), sq_nonneg (C * (x - r) + S * y)]
  rcases le_or_gt x (-r) with hxl | hxl
  · -- Left quarter-disk: `(x + r)² + y² ≤ 1`.
    have hm : max (|x| - r) 0 = -x - r := by
      rw [abs_of_neg (by linarith)]; exact max_eq_left (by linarith)
    rw [hm] at hh
    left
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    nlinarith [sq_nonneg (C * (x + r) + S * y), sq_nonneg (-S * (x + r) + C * y)]
  · -- Middle: `|x| < r` and `x² + y² ≥ r²`.
    have hax : |x| < r := abs_lt.mpr ⟨by linarith, hxr⟩
    have hm : max (|x| - r) 0 = 0 := max_eq_right (by linarith)
    rw [hm] at hh
    have hX1 : C * x + S * y - r * C ≤ 1 := by nlinarith
    have hY1 : -S * x + C * y - r * S ≤ 1 := by nlinarith
    by_cases hY : 0 ≤ -S * x + C * y - r * S
    · exact Or.inl ⟨hX1, hY, hY1⟩
    · right
      refine ⟨?_, hX1, hY1⟩
      by_contra hX
      push_neg at hX hY
      -- `S y < C (r - x)` and `C y < S (x + r)`, so `C S y² < C S (r² - x²) ≤ C S y²`.
      have a1 : S * y < C * (r - x) := by linarith
      have a2 : C * y < S * (x + r) := by linarith
      have hSy : 0 ≤ S * y := mul_nonneg hS hy0
      have hCy : 0 ≤ C * y := mul_nonneg hC hy0
      have := mul_lt_mul'' a1 a2 hSy hCy
      nlinarith [mul_nonneg hC hS]

/-- The angle turned by time `t`. -/
noncomputable def φ (t : ℝ) : ℝ := π / 2 * max 0 (min (3 * t - 1) 1)

/-- The translation before turning. -/
noncomputable def s₁ (t : ℝ) : ℝ := max 0 (min (1 - 3 * t) 1)

/-- The translation after turning. -/
noncomputable def s₂ (t : ℝ) : ℝ := max 0 (min (3 * t - 2) 1)

/-- The translation at time `t`. -/
noncomputable def v (t : ℝ) : Plane :=
  !₂[-r * cos (φ t) - s₁ t, -r * sin (φ t) - s₂ t]

lemma φ_mem (t : ℝ) : 0 ≤ φ t ∧ φ t ≤ π / 2 := by
  have := pi_pos
  unfold φ
  constructor
  · positivity
  · have : max 0 (min (3 * t - 1) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    nlinarith [le_max_left 0 (min (3 * t - 1) 1)]

lemma s₁_mul (t : ℝ) : s₁ t * sin (φ t) = 0 := by
  unfold s₁ φ
  rcases le_total t (1 / 3) with ht | ht
  · rw [show max 0 (min (3 * t - 1) 1) = 0 from max_eq_left (min_le_of_left_le (by linarith))]
    simp
  · rw [show max 0 (min (1 - 3 * t) 1) = 0 from max_eq_left (min_le_of_left_le (by linarith))]
    simp

lemma s₂_mul (t : ℝ) : s₂ t * cos (φ t) = 0 := by
  unfold s₂ φ
  rcases le_total t (2 / 3) with ht | ht
  · rw [show max 0 (min (3 * t - 2) 1) = 0 from max_eq_left (min_le_of_left_le (by linarith))]
    simp
  · rw [show max 0 (min (3 * t - 1) 1) = 1 by
      rw [min_eq_right (by linarith)]; exact max_eq_right zero_le_one]
    simp

lemma motion_F (t x y : ℝ) :
    motion (-φ t) (v t) !₂[x, y] =
      !₂[cos (φ t) * x + sin (φ t) * y - r * cos (φ t) - s₁ t,
        -sin (φ t) * x + cos (φ t) * y - r * sin (φ t) - s₂ t] := by
  ext i
  fin_cases i <;> simp [motion, v, cos_neg, sin_neg] <;> ring

lemma mem_sofa {p : Plane} (hp : p ∈ sofa) :
    ∃ x y, p = !₂[x, y] ∧ |x| ≤ r + 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ r ^ 2 - x ^ 2 ≤ y ^ 2 ∧
      y ^ 2 + (max (|x| - r) 0) ^ 2 ≤ 1 := by
  obtain ⟨⟨x, s⟩, ⟨⟨hx1, hx2⟩, ⟨hs1, hs2⟩⟩, rfl⟩ := hp
  have hx : |x| ≤ r + 1 := abs_le.mpr ⟨by linarith, hx2⟩
  have hgh := g_le_h hx
  have hy0 : g x ≤ g x + s * (h x - g x) := by nlinarith
  have hy1 : g x + s * (h x - g x) ≤ h x := by nlinarith
  exact ⟨x, _, rfl, hx, facts hx hy0 hy1⟩

theorem isMovingSofa : IsMovingSofa sofa := by
  refine ⟨?_, fun t => -φ t, v, ?_, ?_, ?_, ?_, ?_⟩
  · -- Connected: a continuous image of a rectangle.
    apply (isConnected_Icc (by linarith [r_pos])).prod (isConnected_Icc zero_le_one) |>.image
    apply Continuous.continuousOn
    unfold F g h
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  · unfold φ; fun_prop
  · unfold v φ s₁ s₂
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  · rintro t - q ⟨p, hp, rfl⟩
    obtain ⟨x, y, rfl, hx, hy0, hy1, hg, hh⟩ := mem_sofa hp
    rw [motion_F]
    obtain ⟨hφ0, hφ1⟩ := φ_mem t
    have hC : 0 ≤ cos (φ t) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hφ1
    have hS : 0 ≤ sin (φ t) := sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [pi_pos])
    have h1 : 0 ≤ s₁ t := le_max_left _ _
    have h2 : 0 ≤ s₂ t := le_max_left _ _
    have := hall_of_mem hC hS (cos_sq_add_sin_sq (φ t)) h1 h2
      (s₁_mul t) (s₂_mul t) hx hy0 hy1 hg hh
    simp only [hallway, mem_setOf_eq]
    simpa using this
  · rintro q ⟨p, hp, rfl⟩
    obtain ⟨x, y, rfl, hx, hy0, hy1, -, -⟩ := mem_sofa hp
    rw [motion_F]
    have hφ : φ 0 = 0 := by simp [φ]
    have hs : s₁ 0 = 1 := by norm_num [s₁]
    have hs2 : s₂ 0 = 0 := by norm_num [s₂]
    simp only [start, mem_setOf_eq, hφ, hs, hs2, cos_zero, sin_zero]
    have := (abs_le.mp hx).2
    simp
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro q ⟨p, hp, rfl⟩
    obtain ⟨x, y, rfl, hx, hy0, hy1, -, -⟩ := mem_sofa hp
    rw [motion_F]
    have hφ : φ 1 = π / 2 := by norm_num [φ]
    have hs : s₁ 1 = 0 := by norm_num [s₁]
    have hs2 : s₂ 1 = 1 := by norm_num [s₂]
    simp only [finish, mem_setOf_eq, hφ, hs, hs2, cos_pi_div_two, sin_pi_div_two]
    have := (abs_le.mp hx).1
    simp
    refine ⟨by linarith, by linarith, by linarith⟩

/-- `(p 0, p 1)`, which preserves volume. -/
noncomputable def toProd (p : Plane) : ℝ × ℝ := MeasurableEquiv.finTwoArrow (WithLp.ofLp p)

lemma toProd_preserving : MeasurePreserving toProd :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma g_cont : Continuous g := by unfold g; fun_prop
lemma h_cont : Continuous h := by unfold h; fun_prop

/-- `regionBetween g h s` is open in the second coordinate (`p.2 ∈ Ioo (g p.1) (h p.1)`), so
each of its points has `g x < y < h x`, in particular `h x - g x > 0`. (Where `g x = h x`, as at
`x = ±(r + 1)`, the interval is empty and there are no points.) Each such point is `F (x, s)` with
`s = (y - g x) / (h x - g x) ∈ [0, 1]`. -/
lemma region_subset :
    toProd ⁻¹' regionBetween g h (Icc (-r - 1) (r + 1)) ⊆ sofa := by
  rintro p ⟨hx, hy⟩
  simp only [toProd, MeasurableEquiv.finTwoArrow_apply] at hx hy
  obtain ⟨hgy, hyh⟩ : g (p 0) < p 1 ∧ p 1 < h (p 0) := hy
  have hpos : 0 < h (p 0) - g (p 0) := by linarith
  refine ⟨(p 0, (p 1 - g (p 0)) / (h (p 0) - g (p 0))), ⟨hx, ?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith) hpos.le
  · rw [div_le_one hpos]; linarith
  · ext i
    fin_cases i
    · simp [F]
    · simp [F]; field_simp [hpos.ne']; ring

/-- `∫_{-1}^{1} √(1 - u²) du` split at 0. -/
lemma integral_h : ∫ x in (-r - 1)..(r + 1), h x = 2 * r + π / 2 := by
  have hr := r_pos
  have i1 : IntervalIntegrable h volume (-r - 1) (-r) := h_cont.intervalIntegrable _ _
  have i2 : IntervalIntegrable h volume (-r) r := h_cont.intervalIntegrable _ _
  have i3 : IntervalIntegrable h volume r (r + 1) := h_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have e1 : ∫ x in (-r - 1)..(-r), h x = ∫ x in (-1 : ℝ)..0, √(1 - x ^ 2) := by
    rw [show (-1 : ℝ) = -r - 1 + r by ring, show (0 : ℝ) = -r + r by ring,
      ← intervalIntegral.integral_comp_add_right (fun x => √(1 - x ^ 2)) r]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    simp only [h]
    congr 2
    rw [abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.2])]
    ring
  have e2 : ∫ x in (-r)..r, h x = 2 * r := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp; ring
    · intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      simp only [h]
      rw [max_eq_right (by linarith [abs_le.mpr ⟨hx.1, hx.2⟩])]
      simp
  have e3 : ∫ x in r..(r + 1), h x = ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) := by
    have key := intervalIntegral.integral_comp_sub_right (fun x => √(1 - x ^ 2)) (a := r)
      (b := r + 1) r
    simp only [sub_self, add_sub_cancel_left] at key
    rw [← key]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    simp only [h]
    rw [abs_of_nonneg (by linarith [hx.1]), max_eq_left (by linarith [hx.1])]
  rw [e1, e2, e3]
  have := integral_sqrt_one_sub_sq
  have hc : Continuous fun x : ℝ => √(1 - x ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)] at this
  linarith

lemma integral_g : ∫ x in (-r - 1)..(r + 1), g x = π / 2 * r ^ 2 := by
  have hr := r_pos
  have i1 : IntervalIntegrable g volume (-r - 1) (-r) := g_cont.intervalIntegrable _ _
  have i2 : IntervalIntegrable g volume (-r) r := g_cont.intervalIntegrable _ _
  have i3 : IntervalIntegrable g volume r (r + 1) := g_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have zero : ∀ a b : ℝ, (∀ x ∈ uIcc a b, r ^ 2 ≤ x ^ 2) → ∫ x in a..b, g x = 0 := by
    intro a b hab
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      simp only [g]
      exact Real.sqrt_eq_zero'.mpr (by linarith [hab x hx])
  rw [zero (-r - 1) (-r) (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx; nlinarith [hx.1, hx.2]),
    zero r (r + 1) (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx; nlinarith [hx.1, hx.2])]
  have e : ∫ x in (-r)..r, g x = r * ∫ x in (-r)..r, √(1 - (x / r) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g]
    rw [show r ^ 2 - x ^ 2 = r ^ 2 * (1 - (x / r) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [e, intervalIntegral.integral_comp_div (fun x => √(1 - x ^ 2)) hr.ne',
    show -r / r = -1 by field_simp, div_self hr.ne', integral_sqrt_one_sub_sq]
  simp
  ring

theorem volume_sofa : ENNReal.ofReal (14 / 11 + 36 * π / 121) ≤ volume sofa := by
  have hr := r_pos
  have hs : MeasurableSet (Icc (-r - 1) (r + 1)) := measurableSet_Icc
  have hR : MeasurableSet (regionBetween g h (Icc (-r - 1) (r + 1))) :=
    measurableSet_regionBetween g_cont.measurable h_cont.measurable hs
  calc ENNReal.ofReal (14 / 11 + 36 * π / 121)
      = volume (regionBetween g h (Icc (-r - 1) (r + 1))) := by
        rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral
          (g_cont.integrableOn_Icc) (h_cont.integrableOn_Icc) hs
          (fun x hx => g_le_h (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))]
        congr 1
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        simp only [Pi.sub_apply]
        rw [intervalIntegral.integral_sub (h_cont.intervalIntegrable _ _)
          (g_cont.intervalIntegrable _ _), integral_h, integral_g]
        norm_num [r]
        ring
    _ = volume (toProd ⁻¹' regionBetween g h (Icc (-r - 1) (r + 1))) :=
        (toProd_preserving.measure_preimage hR.nullMeasurableSet).symm
    _ ≤ volume sofa := measure_mono region_subset

/-- The moving sofa constant is at least `2.2074 = 11037 / 5000`. -/
theorem lower : RadicalLowerBound [(11037, 1)] 5000 := by
  refine ⟨sofa, isMovingSofa, le_trans ?_ volume_sofa⟩
  apply ENNReal.ofReal_le_ofReal
  have hrad : radical [(11037, 1)] 5000 = (2.2074 : ℝ) := by norm_num [radical]
  rw [hrad]
  have := pi_gt_d6
  linarith

end LeapsInBounds.Proofs.MovingSofaHammersley
