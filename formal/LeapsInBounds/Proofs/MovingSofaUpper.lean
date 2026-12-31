import LeapsInBounds.Statements.MovingSofa
import Mathlib

/-!
# The moving sofa constant is at most 2√2 (Hammersley's bound)

Write `y_t(p)` and `x_t(p)` for the coordinates of the point `p` of the sofa at time `t`. At
time `0` the sofa is in the horizontal arm, so `0 ≤ y_0 ≤ 1` on it; at time `1` it is in the
vertical arm, so `0 ≤ x_1 ≤ 1`; and at every time `t` each of its points has `0 ≤ y_t ≤ 1` or
`0 ≤ x_t ≤ 1`, since the hallway lies in the union of these two strips. Each of `y_0`, `y_t`,
`x_t` is an affine function of `p` with a unit gradient, and the set where two of them lie in
`[0, 1]` is a parallelogram of area `1 / |det|`, the determinant of their gradients (`strip_vol`).

Let `α(t) = θ(t) - θ(0)` be the angle the sofa has turned through.

* If `cos² α(t) = 1/2` at some `t`, then the sofa lies in the union of the parallelograms
  `{y_0, y_t ∈ [0, 1]}` and `{y_0, x_t ∈ [0, 1]}`, whose determinants are `-sin α(t)` and
  `-cos α(t)`, both of absolute value `1/√2`; so its area is at most `√2 + √2`.
* Otherwise `cos² α - 1/2` is continuous, positive at `t = 0` and never zero, so it is positive
  at `t = 1` (intermediate value theorem). The sofa lies in `{y_0, x_1 ∈ [0, 1]}`, whose
  determinant is `-cos α(1)`, of absolute value above `1/2`; so its area is less than `2`.

The proof was written by an AI agent (Claude Opus 5.5).
-/

namespace LeapsInBounds.Proofs.MovingSofaUpper

open Real MeasureTheory Set LeapsInBounds.MovingSofa

/-- The set where two affine functions with gradients `(a₁, b₁)` and `(a₂, b₂)` both lie in
`[0, 1]` has area `1 / |a₁ b₂ - b₁ a₂|`. -/
lemma strip_vol (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (hD : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    volume {p : Plane | (0 ≤ a₁ * p 0 + b₁ * p 1 + c₁ ∧ a₁ * p 0 + b₁ * p 1 + c₁ ≤ 1) ∧
      (0 ≤ a₂ * p 0 + b₂ * p 1 + c₂ ∧ a₂ * p 0 + b₂ * p 1 + c₂ ≤ 1)} =
      ENNReal.ofReal (|a₁ * b₂ - b₁ * a₂|⁻¹) := by
  set f := Matrix.toLin' !![a₁, b₁; a₂, b₂] with hf
  set box : Set (Fin 2 → ℝ) := Icc ![-c₁, -c₂] ![1 - c₁, 1 - c₂]
  have hdet : LinearMap.det f = a₁ * b₂ - b₁ * a₂ := by
    rw [hf, LinearMap.det_toLin', Matrix.det_fin_two_of]
  have hset : {p : Plane | (0 ≤ a₁ * p 0 + b₁ * p 1 + c₁ ∧ a₁ * p 0 + b₁ * p 1 + c₁ ≤ 1) ∧
      (0 ≤ a₂ * p 0 + b₂ * p 1 + c₂ ∧ a₂ * p 0 + b₂ * p 1 + c₂ ≤ 1)} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (f ⁻¹' box) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, box, mem_Icc, Pi.le_def, Fin.forall_fin_two, hf,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, MeasurableEquiv.coe_toLp_symm]
    change _ ↔ (-c₁ ≤ a₁ * p 0 + b₁ * p 1 ∧ -c₂ ≤ a₂ * p 0 + b₂ * p 1) ∧
      (a₁ * p 0 + b₁ * p 1 ≤ 1 - c₁ ∧ a₂ * p 0 + b₂ * p 1 ≤ 1 - c₂)
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [hset, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage_equiv,
    Measure.addHaar_preimage_linearMap _ (by rwa [hdet]), Real.volume_Icc_pi, hdet]
  simp [abs_inv]

/-- The upper bound `2√2`, as `radical [(2, 2)] 1`. -/
theorem upper : RadicalUpperBound [(2, 2)] 1 := by
  have hrad : radical [(2, 2)] 1 = 2 * √2 := by simp [radical]
  unfold RadicalUpperBound UpperBound
  rw [hrad]
  refine ⟨by positivity, ?_⟩
  rintro S ⟨-, θ, v, hθ, hv, hall, hstart, hfin⟩
  -- The coordinates of a point of the sofa at time `t`.
  have hm0 : ∀ t (p : Plane), motion (θ t) (v t) p 0 =
      cos (θ t) * p 0 + (-sin (θ t)) * p 1 + v t 0 := by
    intro t p; simp [motion]; ring
  have hm1 : ∀ t (p : Plane), motion (θ t) (v t) p 1 =
      sin (θ t) * p 0 + cos (θ t) * p 1 + v t 1 := by
    intro t p; simp [motion]
  have hS0 : ∀ p ∈ S, 0 ≤ sin (θ 0) * p 0 + cos (θ 0) * p 1 + v 0 1 ∧
      sin (θ 0) * p 0 + cos (θ 0) * p 1 + v 0 1 ≤ 1 := by
    intro p hp
    have := hstart (mem_image_of_mem _ hp)
    simp only [start, mem_ofPred_eq, hm1] at this
    exact ⟨this.2.1, this.2.2⟩
  have hS1 : ∀ p ∈ S, 0 ≤ cos (θ 1) * p 0 + (-sin (θ 1)) * p 1 + v 1 0 ∧
      cos (θ 1) * p 0 + (-sin (θ 1)) * p 1 + v 1 0 ≤ 1 := by
    intro p hp
    have := hfin (mem_image_of_mem _ hp)
    simp only [finish, mem_ofPred_eq, hm0] at this
    exact ⟨this.1, this.2.1⟩
  have hSt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S,
      (0 ≤ sin (θ t) * p 0 + cos (θ t) * p 1 + v t 1 ∧
        sin (θ t) * p 0 + cos (θ t) * p 1 + v t 1 ≤ 1) ∨
      (0 ≤ cos (θ t) * p 0 + (-sin (θ t)) * p 1 + v t 0 ∧
        cos (θ t) * p 0 + (-sin (θ t)) * p 1 + v t 0 ≤ 1) := by
    intro t ht p hp
    have := hall t ht (mem_image_of_mem _ hp)
    simp only [hallway, mem_ofPred_eq, hm0, hm1] at this
    rcases this with h | h
    · exact Or.inl ⟨h.2.1, h.2.2⟩
    · exact Or.inr ⟨h.1, h.2.1⟩
  by_cases hc : ∃ t ∈ Icc (0 : ℝ) 1, cos (θ t - θ 0) ^ 2 = 1 / 2
  · obtain ⟨t, ht, hct⟩ := hc
    have hst : sin (θ t - θ 0) ^ 2 = 1 / 2 := by
      nlinarith [sin_sq_add_cos_sq (θ t - θ 0)]
    have dA : sin (θ 0) * cos (θ t) - cos (θ 0) * sin (θ t) = -sin (θ t - θ 0) := by
      rw [sin_sub]; ring
    have dB : sin (θ 0) * (-sin (θ t)) - cos (θ 0) * cos (θ t) = -cos (θ t - θ 0) := by
      rw [cos_sub]; ring
    -- `|d|⁻¹ = √2` when `d² = 1/2`.
    have key : ∀ d : ℝ, d ^ 2 = 1 / 2 → |d|⁻¹ = √2 := by
      intro d hd
      have h2 : (|d|⁻¹) ^ 2 = 2 := by rw [inv_pow, sq_abs, hd]; norm_num
      rw [← h2, Real.sqrt_sq (by positivity)]
    have hA := strip_vol (sin (θ 0)) (cos (θ 0)) (v 0 1) (sin (θ t)) (cos (θ t)) (v t 1)
      (by rw [dA]; intro h; rw [neg_eq_zero] at h; rw [h] at hst; norm_num at hst)
    have hB := strip_vol (sin (θ 0)) (cos (θ 0)) (v 0 1) (cos (θ t)) (-sin (θ t)) (v t 0)
      (by rw [dB]; intro h; rw [neg_eq_zero] at h; rw [h] at hct; norm_num at hct)
    rw [dA, key _ (by rw [neg_sq]; exact hst)] at hA
    rw [dB, key _ (by rw [neg_sq]; exact hct)] at hB
    calc volume S ≤ volume ({p : Plane | (0 ≤ sin (θ 0) * p 0 + cos (θ 0) * p 1 + v 0 1 ∧
            sin (θ 0) * p 0 + cos (θ 0) * p 1 + v 0 1 ≤ 1) ∧
            (0 ≤ sin (θ t) * p 0 + cos (θ t) * p 1 + v t 1 ∧
            sin (θ t) * p 0 + cos (θ t) * p 1 + v t 1 ≤ 1)} ∪
          {p : Plane | (0 ≤ sin (θ 0) * p 0 + cos (θ 0) * p 1 + v 0 1 ∧
            sin (θ 0) * p 0 + cos (θ 0) * p 1 + v 0 1 ≤ 1) ∧
            (0 ≤ cos (θ t) * p 0 + (-sin (θ t)) * p 1 + v t 0 ∧
            cos (θ t) * p 0 + (-sin (θ t)) * p 1 + v t 0 ≤ 1)}) := by
          apply measure_mono
          intro p hp
          rcases hSt t ht p hp with h | h
          · exact Or.inl ⟨hS0 p hp, h⟩
          · exact Or.inr ⟨hS0 p hp, h⟩
      _ ≤ _ := measure_union_le _ _
      _ = ENNReal.ofReal √2 + ENNReal.ofReal √2 := by rw [hA, hB]
      _ = ENNReal.ofReal (2 * √2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  · push Not at hc
    -- `cos² α - 1/2` stays positive up to `t = 1`.
    have hpos : 1 / 2 < cos (θ 1 - θ 0) ^ 2 := by
      by_contra hle
      push Not at hle
      have hcont : ContinuousOn (fun t => cos (θ t - θ 0) ^ 2 - 1 / 2) (Icc 0 1) := by
        fun_prop
      have h0 : (0 : ℝ) ∈ Icc ((fun t => cos (θ t - θ 0) ^ 2 - 1 / 2) 1)
          ((fun t => cos (θ t - θ 0) ^ 2 - 1 / 2) 0) := by
        simp only [sub_self, cos_zero, mem_Icc]
        constructor <;> linarith
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc' (zero_le_one) hcont h0
      exact hc t ht (by simp only at h; linarith)
    have dC : sin (θ 0) * (-sin (θ 1)) - cos (θ 0) * cos (θ 1) = -cos (θ 1 - θ 0) := by
      rw [cos_sub]; ring
    have hgt : 1 / 2 < |cos (θ 1 - θ 0)| := by
      by_contra h
      push Not at h
      have := sq_abs (cos (θ 1 - θ 0))
      nlinarith [abs_nonneg (cos (θ 1 - θ 0))]
    have hC := strip_vol (sin (θ 0)) (cos (θ 0)) (v 0 1) (cos (θ 1)) (-sin (θ 1)) (v 1 0)
      (by rw [dC, neg_ne_zero]; intro h; rw [h, abs_zero] at hgt; norm_num at hgt)
    rw [dC, abs_neg] at hC
    calc volume S ≤ volume {p : Plane | (0 ≤ sin (θ 0) * p 0 + cos (θ 0) * p 1 + v 0 1 ∧
            sin (θ 0) * p 0 + cos (θ 0) * p 1 + v 0 1 ≤ 1) ∧
            (0 ≤ cos (θ 1) * p 0 + (-sin (θ 1)) * p 1 + v 1 0 ∧
            cos (θ 1) * p 0 + (-sin (θ 1)) * p 1 + v 1 0 ≤ 1)} :=
          measure_mono fun p hp => ⟨hS0 p hp, hS1 p hp⟩
      _ = ENNReal.ofReal (|cos (θ 1 - θ 0)|⁻¹) := hC
      _ ≤ ENNReal.ofReal (2 * √2) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : |cos (θ 1 - θ 0)|⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have h2 : (1 : ℝ) ≤ √2 := by
            rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
          linarith

end LeapsInBounds.Proofs.MovingSofaUpper
