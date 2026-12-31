import LeapsInBounds.Statements.Autocorrelation
import Mathlib

/-!
# The trivial bounds for three autocorrelation constants

All three come from `∫ (f * f) = (∫ f)² = 1` (and `∫ (autocorrelation of f) = 1`), by Fubini
(`integral_convolution`).

* Autoconvolution supremum, `C ≥ 1`: for `f` vanishing outside `[-1/4, 1/4]`, `f * f` vanishes
  outside `[-1/2, 1/2]`, an interval of length 1. So if `f * f < 1` everywhere, its integral
  would be less than 1.
* Signed autoconvolution supremum, `C ≥ 1`: the same, since `|f * f| ≥ f * f`, with no sign
  condition on `f`.
* Barnard–Steinerberger, `C ≤ 1/2`: the autocorrelation `g` of `f ≥ 0` is nonnegative, even, and
  has integral 1. If it were above `1/2` on all of `[0, 1]`, it would be above `1/2` on
  `[-1, 0]` too, and its integral over `[-1, 1]` would exceed 1.

The proofs were written by an AI agent (Claude Opus 5.5).
-/

namespace LeapsInBounds.Proofs.AutocorrelationTrivial

open MeasureTheory Set LeapsInBounds.Autocorrelation
open scoped Convolution

/-- A function with nonzero integral is integrable. -/
lemma integrable_of_integral_eq_one {f : ℝ → ℝ} (h : ∫ x, f x = 1) : Integrable f := by
  by_contra hf
  rw [integral_undef hf] at h
  exact zero_ne_one h

/-- The autoconvolution is the convolution of `f` with itself. -/
lemma autoconv_eq (f : ℝ → ℝ) (t : ℝ) :
    autoconv f t = (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) t := by
  simp only [autoconv, convolution, ContinuousLinearMap.mul_apply']
  congr 1
  ext x
  ring

lemma integrable_autoconv {f : ℝ → ℝ} (hf : Integrable f) : Integrable (autoconv f) := by
  have := hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  exact (autoconv_eq f t).symm

lemma integral_autoconv {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ t, autoconv f t = (∫ x, f x) * ∫ x, f x := by
  simp_rw [autoconv_eq]
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hf

/-- The autocorrelation is the convolution of `x ↦ f (-x)` with `f`. -/
lemma autocorr_eq (f : ℝ → ℝ) (t : ℝ) :
    autocorr f t = ((fun x => f (-x)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) t := by
  simp only [autocorr, convolution, ContinuousLinearMap.mul_apply']
  rw [← integral_neg_eq_self]
  congr 1
  ext x
  first
    | rfl
    | (congr 1; congr 1; ring)
    | (rw [show -x + t = t - x by ring])
    | (rw [mul_comm]; congr 1; congr 1; ring)

lemma integrable_autocorr {f : ℝ → ℝ} (hf : Integrable f) : Integrable (autocorr f) := by
  have := hf.comp_neg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  exact (autocorr_eq f t).symm

lemma integral_autocorr {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ t, autocorr f t = (∫ x, f x) * ∫ x, f x := by
  simp_rw [autocorr_eq]
  rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.comp_neg hf]
  simp only [ContinuousLinearMap.mul_apply']
  rw [integral_neg_eq_self (fun x => f x)]

lemma autocorr_neg (f : ℝ → ℝ) (t : ℝ) : autocorr f (-t) = autocorr f t := by
  simp only [autocorr]
  rw [← integral_add_right_eq_self (fun x => f x * f (x + -t)) t]
  congr 1
  ext x
  rw [show x + t + -t = x by ring]
  ring

lemma autocorr_nonneg {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x) (t : ℝ) : 0 ≤ autocorr f t :=
  integral_nonneg fun x => mul_nonneg (h0 x) (h0 (x + t))

/-- `f * f` vanishes outside `[-1/2, 1/2]` when `f` vanishes outside `[-1/4, 1/4]`. -/
lemma autoconv_eq_zero {f : ℝ → ℝ} (hs : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → f x = 0) {t : ℝ}
    (ht : t ∉ Icc (-1 / 2 : ℝ) (1 / 2)) : autoconv f t = 0 := by
  unfold autoconv
  rw [← integral_zero ℝ ℝ]
  congr 1
  ext x
  by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
  · have : t - x ∉ Icc (-1 / 4 : ℝ) (1 / 4) := by
      intro h
      apply ht
      obtain ⟨a, b⟩ := h
      obtain ⟨c, d⟩ := hx
      constructor <;> linarith
    rw [hs _ this, zero_mul]
  · rw [hs x hx, mul_zero]

/-- If `∫ g = 1` and `g` vanishes outside `[-1/2, 1/2]`, then `g ≥ 1` somewhere. -/
lemma exists_one_le {g : ℝ → ℝ} (hg : Integrable g) (h1 : ∫ t, g t = 1)
    (hz : ∀ t, t ∉ Icc (-1 / 2 : ℝ) (1 / 2) → g t = 0) : ∃ t, 1 ≤ g t := by
  by_contra hc
  push_neg at hc
  have hI : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), g t = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, h1]
  have hpos : 0 < ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), (1 - g t) := by
    have hint : IntegrableOn (fun t => 1 - g t) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
      (integrableOn_const (by simp)).sub hg.integrableOn
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => by simp only [Pi.zero_apply]; linarith [hc t]) hint]
    have : Function.support (fun t => 1 - g t) = univ := by
      ext t; simp only [Function.mem_support, mem_univ, iff_true]; linarith [hc t]
    rw [this, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  rw [integral_sub (integrableOn_const (by simp)) hg.integrableOn, hI] at hpos
  simp at hpos
  norm_num at hpos

/-- The autoconvolution supremum is at least 1. -/
theorem autoconvolution_lower : AutoconvolutionSupremum.RadicalLowerBound [(1, 1)] 1 := by
  intro f hf
  obtain ⟨-, -, hs, h1⟩ := hf
  have hi := integrable_of_integral_eq_one h1
  have hrad : radical [(1, 1)] 1 = (1 : ℝ) := by norm_num [radical]
  rw [hrad]
  exact exists_one_le (integrable_autoconv hi) (by rw [integral_autoconv hi, h1, one_mul])
    fun t ht => autoconv_eq_zero hs ht

/-- The signed autoconvolution supremum is at least 1. -/
theorem signed_autoconvolution_lower :
    SignedAutoconvolutionSupremum.RadicalLowerBound [(1, 1)] 1 := by
  intro f hf
  obtain ⟨-, hs, h1⟩ := hf
  have hi := integrable_of_integral_eq_one h1
  have hrad : radical [(1, 1)] 1 = (1 : ℝ) := by norm_num [radical]
  rw [hrad]
  obtain ⟨t, ht⟩ := exists_one_le (integrable_autoconv hi)
    (by rw [integral_autoconv hi, h1, one_mul]) fun t ht => autoconv_eq_zero hs ht
  exact ⟨t, ht.trans (le_abs_self _)⟩

/-- The Barnard–Steinerberger constant is at most 1/2. -/
theorem barnard_steinerberger_upper : BarnardSteinerberger.RadicalUpperBound [(1, 1)] 2 := by
  intro f hf
  obtain ⟨-, h0, h1⟩ := hf
  have hi := integrable_of_integral_eq_one h1
  have hrad : radical [(1, 1)] 2 = (1 / 2 : ℝ) := by norm_num [radical]
  rw [hrad]
  by_contra hc
  push_neg at hc
  have hg := integrable_autocorr hi
  have htot : ∫ t, autocorr f t = 1 := by rw [integral_autocorr hi, h1, one_mul]
  have hnn := autocorr_nonneg h0
  -- `∫_{[0,1]} g > 1/2`.
  have hA : 1 / 2 < ∫ t in Icc (0 : ℝ) 1, autocorr f t := by
    have hpos : 0 < ∫ t in Icc (0 : ℝ) 1, (autocorr f t - 1 / 2) := by
      have hint : IntegrableOn (fun t => autocorr f t - 1 / 2) (Icc (0 : ℝ) 1) :=
        hg.integrableOn.sub (integrableOn_const (by simp))
      rw [integral_pos_iff_support_of_nonneg_ae ?_ hint]
      · have : Function.support (fun t => autocorr f t - 1 / 2) ∩ Icc (0 : ℝ) 1 =
            Icc (0 : ℝ) 1 := by
          ext t
          simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
          intro ht; linarith [hc t ht]
        rw [Measure.restrict_apply' measurableSet_Icc, this, Real.volume_Icc]
        norm_num
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        exact Filter.Eventually.of_forall fun t ht => by
          simp only [Pi.zero_apply]; linarith [hc t ht]
    rw [integral_sub hg.integrableOn (integrableOn_const (by simp))] at hpos
    simp at hpos
    linarith
  -- The same on `[-1, 0]`, by symmetry.
  have hB : ∫ t in Icc (-1 : ℝ) 0, autocorr f t = ∫ t in Icc (0 : ℝ) 1, autocorr f t := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_of_le (by norm_num)]
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun t => autocorr f t)
    simp only [neg_zero, autocorr_neg] at h
    exact h.symm
  -- So `∫_{[-1,1]} g > 1 = ∫ g`, impossible for `g ≥ 0`.
  have hsplit : ∫ t in Icc (-1 : ℝ) 1, autocorr f t =
      (∫ t in Icc (-1 : ℝ) 0, autocorr f t) + ∫ t in Icc (0 : ℝ) 1, autocorr f t := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable
        hg.intervalIntegrable]
  have hle : ∫ t in Icc (-1 : ℝ) 1, autocorr f t ≤ ∫ t, autocorr f t :=
    setIntegral_le_integral hg (Filter.Eventually.of_forall hnn)
  linarith

end LeapsInBounds.Proofs.AutocorrelationTrivial
