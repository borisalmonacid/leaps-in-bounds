import LeapsInBounds.Statements.Ramsey
import LeapsInBounds.Proofs.RamseyXSR
import LeapsInBounds.Proofs.RamseyTwin.PaleyMathon
import LeapsInBounds.Proofs.RamseyTwin.Paley797Base
import LeapsInBounds.Proofs.RamseyTwin.Paley797S0
import LeapsInBounds.Proofs.RamseyTwin.Paley797S1
import LeapsInBounds.Proofs.RamseyTwin.Paley797S2
import LeapsInBounds.Proofs.RamseyTwin.Paley797S3

/-!
# R(10,11) ≥ 816

The special case `R(k, s+1) ≥ R(k, s) + 2k - 2` of Theorem 3 of Xu, Shao and Radziszowski
(`RamseyXSR.lowerBound`), with `k = s = 10` and `G` the Paley graph `P(797)`.

`P(797)` has no `K_10` in either color: this is the proof in `Ramsey1012`, by the orbit checks of
`RamseyTwin.Paley797S0`–`S3`. The red clique is `Q = {0, 1, 10, 11, 25, 68, 155, 170, 195}`, as in the
witness `ramsey-10-11-lower-816`. The graph `W` on the `w_i` is `K_2 ∪ K_7`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 80000000

namespace LeapsInBounds.Proofs.Ramsey1011

open LeapsInBounds.Proofs.RamseyTwin LeapsInBounds.Proofs.RamseyTwin.Paley797

theorem cn797_noK8 : NoCliqueMask cnRow797 8 (fullMask 198) :=
  noCliqueMask_of_s3_orbits 33 7 cnRow797 cnRow797_tau cnRow797_iota fun
  | ⟨0, _⟩ => Paley797S0.orb_0
  | ⟨1, _⟩ => Paley797S3.orb_1
  | ⟨2, _⟩ => Paley797S1.orb_2
  | ⟨3, _⟩ => Paley797S0.orb_3
  | ⟨4, _⟩ => Paley797S3.orb_4
  | ⟨5, _⟩ => Paley797S2.orb_5
  | ⟨6, _⟩ => Paley797S1.orb_6
  | ⟨7, _⟩ => Paley797S2.orb_7
  | ⟨8, _⟩ => Paley797S2.orb_8
  | ⟨9, _⟩ => Paley797S1.orb_9
  | ⟨10, _⟩ => Paley797S0.orb_10
  | ⟨11, _⟩ => Paley797S1.orb_11
  | ⟨12, _⟩ => Paley797S3.orb_12
  | ⟨13, _⟩ => Paley797S2.orb_13
  | ⟨14, _⟩ => Paley797S3.orb_14
  | ⟨15, _⟩ => Paley797S3.orb_15
  | ⟨16, _⟩ => Paley797S0.orb_16
  | ⟨17, _⟩ => Paley797S0.orb_17
  | ⟨18, _⟩ => Paley797S3.orb_18
  | ⟨19, _⟩ => Paley797S0.orb_19
  | ⟨20, _⟩ => Paley797S0.orb_20
  | ⟨21, _⟩ => Paley797S2.orb_21
  | ⟨22, _⟩ => Paley797S3.orb_22
  | ⟨23, _⟩ => Paley797S3.orb_23
  | ⟨24, _⟩ => Paley797S2.orb_24
  | ⟨25, _⟩ => Paley797S3.orb_25
  | ⟨26, _⟩ => Paley797S2.orb_26
  | ⟨27, _⟩ => Paley797S3.orb_27
  | ⟨28, _⟩ => Paley797S2.orb_28
  | ⟨29, _⟩ => Paley797S2.orb_29
  | ⟨30, _⟩ => Paley797S2.orb_30
  | ⟨31, _⟩ => Paley797S2.orb_31
  | ⟨32, _⟩ => Paley797S2.orb_32
  | ⟨_ + 33, h⟩ => absurd h (by omega)

theorem paley797_ramsey :
    IsSymmIrr 797 paley797Adj ∧
    ¬ HasMonoClique 797 10 paley797Adj true ∧
    ¬ HasMonoClique 797 10 paley797Adj false :=
  field797.paley_ramsey_of_cn01 8
    (paley_noCN01_of_mask_fast 797 198 8 field797 qr797 (fun _ => rfl)
      cnIdx797 cnVert797 cnRow797 cnMap797_ok cnRow797_ok cn797_noK8)

/-- The red 9-clique of `P(797)`. -/
def Q : Fin 9 → Fin 797 := ![0, 1, 10, 11, 25, 68, 155, 170, 195]

theorem hQ : ∀ i j : Fin 9, i ≠ j → paley797Adj (Q i) (Q j) = true := by decide +kernel

/-- The block of `i`: `w_1, w_2` or `w_3, …, w_9`. -/
def blk (i : Fin 9) : Bool := decide (i.val < 2)

/-- `K_2 ∪ K_7` on `Fin 9`. -/
def W (i j : Fin 9) : Bool := decide (i ≠ j) && (blk i == blk j)

theorem hW : IsSymmIrr 9 W := ⟨by decide, by decide⟩

theorem blk_eq {i j : Fin 9} (h : W i j = true) : blk i = blk j := by
  simp only [W, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem W_of_blk {i j : Fin 9} (hij : i ≠ j) (h : blk i = blk j) : W i j = true := by
  simp [W, hij, h]

theorem hWr : ¬ HasMonoClique 9 8 W true := by
  rintro ⟨f, hi, hr⟩
  have hb : ∀ c, blk (f c) = blk (f 0) := fun c =>
    if hc : c = 0 then hc ▸ rfl else blk_eq (hr c 0 hc)
  cases h0 : blk (f 0)
  · have hge : ∀ c, 2 ≤ (f c).val := fun c => by
      have := hb c; rw [h0] at this; simp only [blk, decide_eq_false_iff_not] at this; omega
    obtain ⟨a, b, hab, he⟩ := pigeonhole_lt (by decide : 7 < 8)
      (fun c => (⟨(f c).val - 2, by have := (f c).isLt; omega⟩ : Fin 7))
    apply hi a b hab; apply Fin.ext
    have := congrArg Fin.val he; simp only at this; have := hge a; have := hge b; omega
  · have hlt : ∀ c, (f c).val < 2 := fun c => by
      have := hb c; rw [h0] at this; simpa [blk] using this
    obtain ⟨a, b, hab, he⟩ := pigeonhole_lt (by decide : 2 < 8)
      (fun c => (⟨(f c).val, hlt c⟩ : Fin 2))
    exact hi a b hab (Fin.ext (by have := congrArg Fin.val he; simpa using this))

theorem hWb : ¬ HasMonoClique 9 3 W false := by
  rintro ⟨f, hi, hr⟩
  obtain ⟨a, b, hab, he⟩ := pigeonhole_lt (by decide : 2 < 3)
    (fun c => (⟨(blk (f c)).toNat, by cases blk (f c) <;> decide⟩ : Fin 2))
  have hbl : blk (f a) = blk (f b) := by
    have := congrArg Fin.val he; simp only at this
    cases h1 : blk (f a) <;> cases h2 : blk (f b) <;> simp_all
  have := hr a b hab
  rw [W_of_blk (hi a b hab) hbl] at this
  cases this

theorem paley797_red : ¬ HasMonoClique 797 10 paley797Adj true := paley797_ramsey.2.1
theorem paley797_blue : ¬ HasMonoClique 797 10 paley797Adj false := paley797_ramsey.2.2

/-- `R(10,11) ≥ 816`: a graph on 815 vertices with no red `K_10` and no blue `K_11`. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 10 11 816 :=
  RamseyXSR.lowerBound (K := 8) (s := 10) paley797_ramsey.1 hW hQ paley797_red paley797_blue hWr hWb

end LeapsInBounds.Proofs.Ramsey1011
