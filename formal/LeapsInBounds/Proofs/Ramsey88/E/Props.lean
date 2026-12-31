import LeapsInBounds.Proofs.Ramsey88.E.Rows

/-!
# Ramsey88.E.Props — Checked Properties of the Rows, and Steps for Splitting `checkAuto4`

Checks in the kernel, for every pair of vertices below 240, that `rowR4` and `rowB4` are
symmetric, disjoint and loopless, and that they cover every pair of distinct vertices below 140.
These give the hypotheses of `checkAuto4_sound` and `checkPeelChunk4_sound` from
`Ramsey513.Core` for both colors.

It also gives three steps for proving `NoCliqueM4 adj k m` piece by piece, so that the search can
be split into kernel checks of bounded size: removing a list of vertices checked by
`checkPeelChunk4`, removing one vertex whose neighborhood is proved free of `K_(k-1)` separately,
and finishing with `checkAuto4`.
-/

set_option maxRecDepth 200000

namespace LeapsInBounds.Proofs.Ramsey88.E

open LeapsInBounds.Proofs.Ramsey513

/-! ### Finite checks -/

/-- `p i` holds for every `i < n`. -/
def allLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

theorem allLt_sound (p : Nat → Bool) : ∀ n, allLt p n = true → ∀ i, i < n → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    simp only [allLt, Bool.and_eq_true] at h
    if hin : i = n then subst hin; exact h.1
    else exact allLt_sound p n h.2 i (by omega)

/-- Red row of vertex `u`. -/
abbrev R (u : Nat) : M4 := rowR4 (u / 60) (u % 60)
/-- Blue row of vertex `u`. -/
abbrev B (u : Nat) : M4 := rowB4 (u / 60) (u % 60)

/-- Everything needed about the pair `(u, w)`. -/
def pairOk (u w : Nat) : Bool :=
  let ru := (R u).testBit w
  let bu := (B u).testBit w
  (ru == (R w).testBit u) && (bu == (B w).testBit u) && !(ru && bu) &&
    !((u == w) && (ru || bu)) && (!(Nat.blt u 140 && Nat.blt w 140 && !(u == w)) || (ru || bu))

def rowOk (u : Nat) : Bool := allLt (pairOk u) 240

theorem rows_0 : allLt (fun u => rowOk u) 60 = true := by decide +kernel
theorem rows_1 : allLt (fun u => rowOk (u + 60)) 60 = true := by decide +kernel
theorem rows_2 : allLt (fun u => rowOk (u + 120)) 60 = true := by decide +kernel
theorem rows_3 : allLt (fun u => rowOk (u + 180)) 60 = true := by decide +kernel

theorem pairOk_all (u w : Nat) (hu : u < 240) (hw : w < 240) : pairOk u w = true := by
  have hrow : rowOk u = true := by
    if h0 : u < 60 then exact allLt_sound _ 60 rows_0 u h0
    else if h1 : u < 120 then
      have := allLt_sound _ 60 rows_1 (u - 60) (by omega)
      simpa [show u - 60 + 60 = u by omega] using this
    else if h2 : u < 180 then
      have := allLt_sound _ 60 rows_2 (u - 120) (by omega)
      simpa [show u - 120 + 120 = u by omega] using this
    else
      have := allLt_sound _ 60 rows_3 (u - 180) (by omega)
      simpa [show u - 180 + 180 = u by omega] using this
  exact allLt_sound _ 240 hrow w hw

theorem M4.testBit_ge (m : M4) (w : Nat) (hw : 240 ≤ w) : m.testBit w = false := by
  unfold M4.testBit
  split <;> first | omega | rfl

theorem M4.testBit_lt (m : M4) (w : Nat) (h : m.testBit w = true) : w < 240 := by
  if hw : w < 240 then exact hw
  else rw [M4.testBit_ge m w (by omega)] at h; cases h

/-! ### The facts used -/

theorem R_symm (u w : Nat) (hu : u < 240) (hw : w < 240) : (R u).testBit w = (R w).testBit u := by
  have h := pairOk_all u w hu hw
  simp only [pairOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem B_symm (u w : Nat) (hu : u < 240) (hw : w < 240) : (B u).testBit w = (B w).testBit u := by
  have h := pairOk_all u w hu hw
  simp only [pairOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem R_B_disj (u w : Nat) (hu : u < 240) (h : (R u).testBit w = true) : (B u).testBit w = false := by
  have hw := M4.testBit_lt _ w h
  have h' := pairOk_all u w hu hw
  simp only [pairOk, Bool.and_eq_true] at h'
  have h3 := h'.1.1.2
  rw [h] at h3; simpa using h3

theorem B_R_disj (u w : Nat) (hu : u < 240) (h : (B u).testBit w = true) : (R u).testBit w = false := by
  cases hr : (R u).testBit w
  · rfl
  · rw [R_B_disj u w hu hr] at h; cases h

theorem R_irr (u : Nat) (hu : u < 240) : (R u).testBit u = false := by
  have h' := pairOk_all u u hu hu
  simp only [pairOk, Bool.and_eq_true] at h'
  have h4 := h'.1.2
  cases hr : (R u).testBit u
  · rfl
  · rw [hr] at h4; simp at h4

theorem B_irr (u : Nat) (hu : u < 240) : (B u).testBit u = false := by
  have h' := pairOk_all u u hu hu
  simp only [pairOk, Bool.and_eq_true] at h'
  have h4 := h'.1.2
  cases hb : (B u).testBit u
  · rfl
  · rw [hb] at h4; simp at h4

theorem R_or_B (u w : Nat) (hu : u < 140) (hw : w < 140) (hne : u ≠ w) :
    (R u).testBit w = false → (B u).testBit w = true := by
  intro hr
  have h' := pairOk_all u w (by omega) (by omega)
  simp only [pairOk, Bool.and_eq_true] at h'
  have h5 := h'.2
  have hu' : Nat.blt u 140 = true := Nat.blt_eq.mpr hu
  have hw' : Nat.blt w 140 = true := Nat.blt_eq.mpr hw
  have hne' : (u == w) = false := beq_false_of_ne hne
  rw [hu', hw', hne', hr] at h5
  simpa using h5

private theorem blk_eq (a b : Nat) (hb : b < 60) : (60 * a + b) / 60 = a := by omega
private theorem off_eq (a b : Nat) (hb : b < 60) : (60 * a + b) % 60 = b := by omega

/-- Hypothesis of `Ramsey513.Core` for the blue search (`adj = rowB4`, `nonAdj = rowR4`). -/
theorem hnonB : ∀ a b w, a < 4 → b < 60 → (rowR4 a b).testBit w = true →
    60 * a + b ≠ w ∧ (rowB4 a b).testBit w = false := by
  intro a b w ha hb h
  have hR : (R (60 * a + b)).testBit w = true := by simpa [R, blk_eq a b hb, off_eq a b hb] using h
  refine ⟨fun he => ?_, ?_⟩
  · rw [he] at hR; rw [R_irr w (by have := M4.testBit_lt _ w h; omega)] at hR; cases hR
  · have := R_B_disj _ w (by omega) hR; simpa [B, blk_eq a b hb, off_eq a b hb] using this

/-- Hypothesis of `Ramsey513.Core` for the red search (`adj = rowR4`, `nonAdj = rowB4`). -/
theorem hnonR : ∀ a b w, a < 4 → b < 60 → (rowB4 a b).testBit w = true →
    60 * a + b ≠ w ∧ (rowR4 a b).testBit w = false := by
  intro a b w ha hb h
  have hB : (B (60 * a + b)).testBit w = true := by simpa [B, blk_eq a b hb, off_eq a b hb] using h
  refine ⟨fun he => ?_, ?_⟩
  · rw [he] at hB; rw [B_irr w (by have := M4.testBit_lt _ w h; omega)] at hB; cases hB
  · have := B_R_disj _ w (by omega) hB; simpa [R, blk_eq a b hb, off_eq a b hb] using this

theorem hsymB : ∀ u w, u < 240 → w < 240 →
    (rowB4 (u / 60) (u % 60)).testBit w = (rowB4 (w / 60) (w % 60)).testBit u := B_symm

theorem hsymR : ∀ u w, u < 240 → w < 240 →
    (rowR4 (u / 60) (u % 60)).testBit w = (rowR4 (w / 60) (w % 60)).testBit u := R_symm

/-! ### Steps -/

section Steps

variable (adj non : Nat → Nat → M4)
  (hnon : ∀ a b w, a < 4 → b < 60 → (non a b).testBit w = true →
    60 * a + b ≠ w ∧ (adj a b).testBit w = false)
  (hsym : ∀ u w, u < 240 → w < 240 →
    (adj (u / 60) (u % 60)).testBit w = (adj (w / 60) (w % 60)).testBit u)

include hnon hsym in
/-- Remove the vertices `L` from `A`, each checked by `checkPeelChunk4`. -/
theorem step_chunk {k : Nat} {L : List (Nat × Nat)} {A B : M4} (hA : A.bounded)
    (hc : checkPeelChunk4 adj non k L A = true) (he : clearList4 L A = B)
    (hB : NoCliqueM4 adj (k + 1) B) : NoCliqueM4 adj (k + 1) A :=
  (checkPeelChunk4_sound adj non hnon hsym k L A hA hc).1 (he ▸ hB)

/-- Remove one vertex `(blk, b)` of `A`, whose neighborhood `N` has no `K_k`. -/
theorem step_big {k blk b : Nat} {A B N : M4} (hblk : blk < 4) (hb : b < 60)
    (hv : A.testBit (60 * blk + b) = true) (he : A.clearAt blk b = B)
    (hN : M4.land (A.clearAt blk b) (adj blk b) = N)
    (h1 : NoCliqueM4 adj k N) (h2 : NoCliqueM4 adj (k + 1) B) : NoCliqueM4 adj (k + 1) A :=
  noCliqueM4_branch adj k blk b A hblk hb hv (hN ▸ h1) (he ▸ h2)

include hnon hsym in
/-- Finish with `checkAuto4`. -/
theorem step_tail {k : Nat} {A : M4} (hA : A.bounded) (h : checkAuto4 adj non k A = true) :
    NoCliqueM4 adj k A :=
  checkAuto4_sound adj non hnon hsym k A hA h

end Steps

/-! ### Short forms of the steps, for each color -/

/-- Vertices as (block, bit) pairs. -/
def pairs (l : List Nat) : List (Nat × Nat) := l.map fun v => (v / 60, v % 60)

theorem bdd {m : M4} (h : (Nat.blt m.b0 (2 ^ 60) && Nat.blt m.b1 (2 ^ 60) && Nat.blt m.b2 (2 ^ 60) &&
    Nat.blt m.b3 (2 ^ 60)) = true) : m.bounded := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem chB {k : Nat} {L : List (Nat × Nat)} {A : M4} (hc : checkPeelChunk4 rowB4 rowR4 k L A = true)
    (hB : NoCliqueM4 rowB4 (k + 1) (clearList4 L A)) (hA : A.bounded := by exact bdd (by decide +kernel)) :
    NoCliqueM4 rowB4 (k + 1) A :=
  step_chunk rowB4 rowR4 hnonB hsymB hA hc rfl hB

theorem chR {k : Nat} {L : List (Nat × Nat)} {A : M4} (hc : checkPeelChunk4 rowR4 rowB4 k L A = true)
    (hB : NoCliqueM4 rowR4 (k + 1) (clearList4 L A)) (hA : A.bounded := by exact bdd (by decide +kernel)) :
    NoCliqueM4 rowR4 (k + 1) A :=
  step_chunk rowR4 rowB4 hnonR hsymR hA hc rfl hB

theorem bgB (blk b : Nat) {k : Nat} {A : M4}
    (h1 : NoCliqueM4 rowB4 k (M4.land (A.clearAt blk b) (rowB4 blk b)))
    (h2 : NoCliqueM4 rowB4 (k + 1) (A.clearAt blk b))
    (hv : A.testBit (60 * blk + b) = true := by decide +kernel)
    (hblk : blk < 4 := by decide) (hb : b < 60 := by decide) : NoCliqueM4 rowB4 (k + 1) A :=
  step_big rowB4 hblk hb hv rfl rfl h1 h2

theorem bgR (blk b : Nat) {k : Nat} {A : M4}
    (h1 : NoCliqueM4 rowR4 k (M4.land (A.clearAt blk b) (rowR4 blk b)))
    (h2 : NoCliqueM4 rowR4 (k + 1) (A.clearAt blk b))
    (hv : A.testBit (60 * blk + b) = true := by decide +kernel)
    (hblk : blk < 4 := by decide) (hb : b < 60 := by decide) : NoCliqueM4 rowR4 (k + 1) A :=
  step_big rowR4 hblk hb hv rfl rfl h1 h2

theorem tlB {k : Nat} {A : M4} (h : checkAuto4 rowB4 rowR4 k A = true := by decide +kernel)
    (hA : A.bounded := by exact bdd (by decide +kernel)) : NoCliqueM4 rowB4 k A :=
  step_tail rowB4 rowR4 hnonB hsymB hA h

theorem tlR {k : Nat} {A : M4} (h : checkAuto4 rowR4 rowB4 k A = true := by decide +kernel)
    (hA : A.bounded := by exact bdd (by decide +kernel)) : NoCliqueM4 rowR4 k A :=
  step_tail rowR4 rowB4 hnonR hsymR hA h

end LeapsInBounds.Proofs.Ramsey88.E
