import LeapsInBounds.Proofs.RamseyTwin.CertCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Heptagon gluing: `R(k + 2, 2a + 2) ≥ 4 R(k + 1, a + 1) + 3k - 3`

The construction is J. A. Liu's (github.com/jamesal1/ramsey_records, records `K8_K14_n834` and
`K10_K14_n1028`, 2026), the heptagon pattern of B. Jang's gluing theorems. This file is an
independent proof of it.

Let `G` on `n` vertices have no red `K_(k+1)` (`3 ≤ k`) and no blue `K_(a+1)`, and let `C` be a red clique
of `G`, given by an injection `Q : Fin c → Fin n`. Put copies of `G` at the positions `1, 2, 5, 6` of
the 7-cycle and copies of `C` at `0, 3, 4`. Two vertices at positions `p, q` over points `x, y` are
joined when `p, q` are neighbours on the cycle and `x = y`, or when they are not neighbours and `xy`
is an edge of `G`. The result, on `4n + 3c` vertices, has no red `K_(k+2)` and no blue `K_(2a+2)`.

The proofs look at the set `T` of pairs (position, point) of a clique or an independent set.
- A clique with two vertices at neighbouring positions has the same point at both; every other
  vertex is at a position next to neither and its point is joined to that point. Two such pairs
  leave no room for a fifth vertex. Otherwise the points form a clique of `G`.
- For an independent set, the positions of one point form an independent set of the 7-cycle (its
  pattern). For a family `F` of patterns, any two of which have positions that are not neighbours,
  the points whose pattern lies in `F` are independent in `G`. Two such families count every
  point as often as it appears, except for at most one extra appearance in total, which comes from
  the copies of `C`. The finite facts about patterns are checked by `decide`.
-/

namespace LeapsInBounds.Proofs.RamseyHept

open LeapsInBounds.Proofs.RamseyTwin Finset

/-- Neighbours on the 7-cycle. -/
def near (p q : Fin 7) : Bool := decide (q = p + 1) || decide (p = q + 1)

theorem near_symm : ∀ p q : Fin 7, near p q = near q p := by decide
theorem near_self : ∀ p : Fin 7, near p p = false := by decide
theorem no_triangle : ∀ p q r : Fin 7, near p q = true → near q r = true → near p r = true → False := by
  decide
theorem two_pairs : ∀ s t s' t' r : Fin 7, near s t = true → near s' t' = true →
    near s s' = false → near s t' = false → near t s' = false → near t t' = false →
    near r s = false → near r t = false → near r s' = false → near r t' = false → False := by
  decide

/-- The positions of the copies of `C`. -/
def Rpos : Finset (Fin 7) := {0, 3, 4}

section
variable {n : ℕ} (G : Fin n → Fin n → Bool)

theorem card_le_of_noMono {k : ℕ} {val : Bool} (h : ¬ HasMonoClique n (k + 1) G val)
    (X : Finset (Fin n)) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G x y = val) : X.card ≤ k := by
  by_contra hc
  obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ X.card by omega)
  let e := Y.equivFinOfCardEq hYc
  apply h
  refine ⟨fun i => (e.symm i).val, fun i j hij heq => hij (e.symm.injective (Subtype.ext heq)), ?_⟩
  intro i j hij
  exact hX _ (hY (e.symm i).2) _ (hY (e.symm j).2)
    (fun heq => hij (e.symm.injective (Subtype.ext heq)))

/-! ### Cliques -/

theorem clique_bound {k : ℕ} (hk : 3 ≤ k) (hG : IsSymmIrr n G)
    (hω : ¬ HasMonoClique n (k + 1) G true) (T : Finset (Fin 7 × Fin n))
    (h1 : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → near u.1 w.1 = true → u.2 = w.2)
    (h2 : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → near u.1 w.1 = false → G u.2 w.2 = true) :
    T.card ≤ k + 1 := by
  have hirr : ∀ x, G x x = false := hG.1
  -- A vertex beside a neighbouring pair is at a position next to neither.
  have away : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → near u.1 w.1 = true → ∀ z ∈ T, z ≠ u → z ≠ w →
      near z.1 u.1 = false ∧ near z.1 w.1 = false := by
    intro u hu w hw huw hn z hz hzu hzw
    have hx := h1 u hu w hw huw hn
    have key : ∀ (s t : Fin 7 × Fin n), s ∈ T → t ∈ T → s ≠ t → near s.1 t.1 = true →
        s.2 = t.2 → z ≠ s → z ≠ t → near z.1 s.1 = false := by
      intro s t hs ht hst hnst hxst hzs hzt
      cases hzs' : near z.1 s.1
      · rfl
      · exfalso
        have e1 := h1 z hz s hs hzs hzs'
        cases hzt' : near z.1 t.1
        · have := h2 z hz t ht hzt hzt'
          rw [e1, hxst, hirr] at this; cases this
        · exact no_triangle s.1 t.1 z.1 hnst (by rw [near_symm]; exact hzt')
            (by rw [near_symm]; exact hzs')
    exact ⟨key u w hu hw huw hn hx hzu hzw,
      key w u hw hu (Ne.symm huw) (by rw [near_symm]; exact hn) hx.symm hzw hzu⟩
  by_cases hnp : ∃ u ∈ T, ∃ w ∈ T, u ≠ w ∧ near u.1 w.1 = true
  · obtain ⟨u, hu, w, hw, huw, hn⟩ := hnp
    have hx := h1 u hu w hw huw hn
    let T' := (T.erase u).erase w
    have hT' : ∀ z ∈ T', z ∈ T ∧ z ≠ u ∧ z ≠ w := by
      intro z hz
      simp only [T', mem_erase] at hz
      exact ⟨hz.2.2, hz.2.1, hz.1⟩
    have hcard : T.card = T'.card + 2 := by
      have h1' : (T.erase u).card = T.card - 1 := card_erase_of_mem hu
      have h2' : T'.card = (T.erase u).card - 1 :=
        card_erase_of_mem (mem_erase.mpr ⟨Ne.symm huw, hw⟩)
      have : 2 ≤ T.card := by
        have : ({u, w} : Finset _) ⊆ T := by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have := card_le_card this
        rw [card_pair huw] at this; exact this
      omega
    by_cases hnp' : ∃ y ∈ T', ∃ z ∈ T', y ≠ z ∧ near y.1 z.1 = true
    · obtain ⟨y, hy, z, hz, hyz, hn'⟩ := hnp'
      obtain ⟨hyT, hyu, hyw⟩ := hT' y hy
      obtain ⟨hzT, hzu, hzw⟩ := hT' z hz
      have hsub : T' ⊆ {y, z} := by
        intro t ht
        obtain ⟨htT, htu, htw⟩ := hT' t ht
        by_contra hnot
        simp only [mem_insert, mem_singleton, not_or] at hnot
        have a1 := away u hu w hw huw hn y hyT hyu hyw
        have a2 := away u hu w hw huw hn z hzT hzu hzw
        have a3 := away u hu w hw huw hn t htT htu htw
        have a4 := away y hyT z hzT hyz hn' t htT hnot.1 hnot.2
        exact two_pairs u.1 w.1 y.1 z.1 t.1 hn hn'
          (by rw [near_symm]; exact a1.1) (by rw [near_symm]; exact a2.1)
          (by rw [near_symm]; exact a1.2) (by rw [near_symm]; exact a2.2)
          a3.1 a3.2 a4.1 a4.2
      have := card_le_card hsub
      rw [card_pair hyz] at this
      omega
    · -- The points of `T'`, with the common point of `u, w`, form a clique of `G`.
      have hpt : ∀ z ∈ T', G u.2 z.2 = true := by
        intro z hz
        obtain ⟨hzT, hzu, hzw⟩ := hT' z hz
        have a := away u hu w hw huw hn z hzT hzu hzw
        rw [hG.2]; exact h2 z hzT u hu hzu a.1
      have hT'G : ∀ y ∈ T', ∀ z ∈ T', y ≠ z → G y.2 z.2 = true := by
        intro y hy z hz hyz
        have hnn : near y.1 z.1 = false := by
          cases h : near y.1 z.1
          · rfl
          · exact absurd ⟨y, hy, z, hz, hyz, h⟩ hnp'
        exact h2 y (hT' y hy).1 z (hT' z hz).1 hyz hnn
      have hinj : Set.InjOn Prod.snd (T' : Set (Fin 7 × Fin n)) := by
        intro y hy z hz heq
        by_contra hyz
        have := hT'G y hy z hz hyz
        rw [heq, hirr] at this; cases this
      let X := insert u.2 (T'.image Prod.snd)
      have hnotin : u.2 ∉ T'.image Prod.snd := by
        intro hm
        obtain ⟨z, hz, hzx⟩ := mem_image.mp hm
        have := hpt z hz
        rw [hzx, hirr] at this; cases this
      have hXc : X.card = T'.card + 1 := by
        rw [card_insert_of_notMem hnotin, card_image_of_injOn hinj]
      have hXG : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G x y = true := by
        intro x hx y hy hxy
        simp only [X, mem_insert, mem_image] at hx hy
        rcases hx with rfl | ⟨z, hz, rfl⟩ <;> rcases hy with rfl | ⟨z', hz', rfl⟩
        · exact absurd rfl hxy
        · exact hpt z' hz'
        · rw [hG.2]; exact hpt z hz
        · exact hT'G z hz z' hz' (fun h => hxy (by rw [h]))
      have := card_le_of_noMono G hω X hXG
      omega
  · have hT'G : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → G y.2 z.2 = true := by
      intro y hy z hz hyz
      have hnn : near y.1 z.1 = false := by
        cases h : near y.1 z.1
        · rfl
        · exact absurd ⟨y, hy, z, hz, hyz, h⟩ hnp
      exact h2 y hy z hz hyz hnn
    have hinj : Set.InjOn Prod.snd (T : Set (Fin 7 × Fin n)) := by
      intro y hy z hz heq
      by_contra hyz
      have := hT'G y hy z hz hyz
      rw [heq, hirr] at this; cases this
    have hXG : ∀ x ∈ T.image Prod.snd, ∀ y ∈ T.image Prod.snd, x ≠ y → G x y = true := by
      intro x hx y hy hxy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      obtain ⟨z', hz', rfl⟩ := mem_image.mp hy
      exact hT'G z hz z' hz' (fun h => hxy (by rw [h]))
    have := card_le_of_noMono G hω _ hXG
    rw [card_image_of_injOn hinj] at this
    omega

/-! ### Independent sets -/

/-- The positions of the point `v` in `T`. -/
def pat (T : Finset (Fin 7 × Fin n)) (v : Fin n) : Finset (Fin 7) :=
  (T.filter (fun u => u.2 = v)).image Prod.fst

theorem mem_pat {T : Finset (Fin 7 × Fin n)} {v : Fin n} {p : Fin 7} :
    p ∈ pat T v ↔ (p, v) ∈ T := by
  simp only [pat, mem_image, mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, rfl⟩, rfl⟩; exact hu
  · intro h; exact ⟨(p, v), ⟨h, rfl⟩, rfl⟩

theorem card_T (T : Finset (Fin 7 × Fin n)) : T.card = ∑ v, (pat T v).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun v _ => ?_
  rw [pat, card_image_of_injOn]
  intro x hx y hy hxy
  simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
  exact Prod.ext hxy (hx.2.trans hy.2.symm)

/-- Two patterns have positions that are not neighbours. -/
def compat (P Q : Finset (Fin 7)) : Bool := decide (∃ p ∈ P, ∃ q ∈ Q, near p q = false)

/-- A family of patterns, given by a list `L` and possibly one more pattern `P0`. -/
def fam (L : List (Finset (Fin 7))) (P0 : Finset (Fin 7)) (P : Finset (Fin 7)) : Bool :=
  decide (P ∈ L) || (decide (P = P0) && compat P0 P0 && L.all (fun Q => compat P0 Q && compat Q P0))

theorem fam_compat (L : List (Finset (Fin 7))) (hL : ∀ P ∈ L, ∀ Q ∈ L, compat P Q = true)
    (P0 : Finset (Fin 7)) : ∀ P Q, fam L P0 P = true → fam L P0 Q = true → compat P Q = true := by
  intro P Q hP hQ
  simp only [fam, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true] at hP hQ
  rcases hP with hP | ⟨⟨⟨rfl, h0⟩, hall⟩⟩ <;> rcases hQ with hQ | ⟨⟨⟨rfl, h0'⟩, hall'⟩⟩
  · exact hL P hP Q hQ
  · exact (hall' P hP).2
  · exact (hall Q hQ).1
  · exact h0

def L1 : List (Finset (Fin 7)) := [{1}, {5}, {1, 5}, {1, 6}, {2, 5}, {2, 6}]
def L2 : List (Finset (Fin 7)) := [{2}, {6}, {1, 5}, {1, 6}, {2, 5}, {2, 6}]

theorem L1_compat : ∀ P ∈ L1, ∀ Q ∈ L1, compat P Q = true := by decide +kernel
theorem L2_compat : ∀ P ∈ L2, ∀ Q ∈ L2, compat P Q = true := by decide +kernel

/-- A pattern: no two of its positions are neighbours. -/
def indepP (P : Finset (Fin 7)) : Bool := decide (∀ p ∈ P, ∀ q ∈ P, near p q = false)

def cnt (F : Finset (Fin 7) → Bool) (P : Finset (Fin 7)) : ℕ := if F P then 1 else 0

/-- Patterns away from the copies of `C` are counted exactly by `L1` and `L2`. -/
theorem D1 : ∀ P : Finset (Fin 7), indepP P = true → (∀ p ∈ P, p ∉ Rpos) →
    P.card ≤ cnt (fun Q => decide (Q ∈ L1)) P + cnt (fun Q => decide (Q ∈ L2)) P := by
  decide +kernel

/-- One point at the copies of `C`: at most one extra. -/
theorem D2 : ∀ P : Finset (Fin 7), indepP P = true →
    P.card ≤ cnt (fam L1 P) P + cnt (fam L2 P) P + 1 := by
  decide +kernel

/-- Two points at the copies of `C`, at positions 3 and 4: at most one extra between them. -/
def hyp3 (P Q : Finset (Fin 7)) : Bool :=
  indepP P && indepP Q && decide (3 ∈ P) && decide (4 ∈ Q) && decide (0 ∉ P) && decide (0 ∉ Q) &&
    decide (4 ∉ P) && decide (3 ∉ Q) && decide (∀ p ∈ P, ∀ q ∈ Q, near p q = true)

theorem D3 : ∀ P Q : Finset (Fin 7), hyp3 P Q = true →
    P.card - (cnt (fam L1 P) P + cnt (fam L2 Q) P) + (Q.card - (cnt (fam L1 P) Q + cnt (fam L2 Q) Q)) ≤ 1 := by
  decide +kernel

theorem cnt_mono (L : List (Finset (Fin 7))) (P0 P : Finset (Fin 7)) :
    cnt (fun Q => decide (Q ∈ L)) P ≤ cnt (fam L P0) P := by
  unfold cnt fam
  by_cases h : P ∈ L <;> simp [h]

variable (Cs : Finset (Fin n))

theorem indep_bound {a : ℕ} (hα : ¬ HasMonoClique n (a + 1) G false)
    (hC : ∀ x ∈ Cs, ∀ y ∈ Cs, x ≠ y → G x y = true) (T : Finset (Fin 7 × Fin n))
    (h1 : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → near u.1 w.1 = true → u.2 ≠ w.2)
    (h2 : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → near u.1 w.1 = false → G u.2 w.2 = false)
    (h3 : ∀ u ∈ T, u.1 ∈ Rpos → u.2 ∈ Cs) : T.card ≤ 2 * a + 1 := by
  -- Patterns are independent sets of the 7-cycle.
  have hind : ∀ v, indepP (pat T v) = true := by
    intro v
    simp only [indepP, decide_eq_true_eq]
    intro p hp q hq
    rw [mem_pat] at hp hq
    by_cases hpq : p = q
    · subst hpq; exact near_self p
    · cases h : near p q
      · rfl
      · exact absurd rfl (h1 (p, v) hp (q, v) hq (fun h' => hpq (congrArg Prod.fst h')) h)
  -- A compatible family gives an independent set of `G`.
  have famX : ∀ F : Finset (Fin 7) → Bool, (∀ P Q, F P = true → F Q = true → compat P Q = true) →
      (∑ v, cnt F (pat T v)) ≤ a := by
    intro F hF
    have : (∑ v, cnt F (pat T v)) = (univ.filter (fun v => F (pat T v) = true)).card := by
      rw [card_filter]; rfl
    rw [this]
    apply card_le_of_noMono G hα
    intro x hx y hy hxy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    have hc := hF _ _ hx hy
    simp only [compat, decide_eq_true_eq] at hc
    obtain ⟨p, hp, q, hq, hpq⟩ := hc
    rw [mem_pat] at hp hq
    exact h2 _ hp _ hq (fun h => hxy (congrArg Prod.snd h)) hpq
  -- The count: the extra appearances `e v` sum to at most one.
  have core : ∀ P1 P2 : Finset (Fin 7),
      (∑ v, ((pat T v).card - (cnt (fam L1 P1) (pat T v) + cnt (fam L2 P2) (pat T v)))) ≤ 1 →
      T.card ≤ 2 * a + 1 := by
    intro P1 P2 he
    have b1 := famX _ (fam_compat L1 L1_compat P1)
    have b2 := famX _ (fam_compat L2 L2_compat P2)
    have hle : ∀ v, (pat T v).card ≤ cnt (fam L1 P1) (pat T v) + cnt (fam L2 P2) (pat T v) +
        ((pat T v).card - (cnt (fam L1 P1) (pat T v) + cnt (fam L2 P2) (pat T v))) :=
      fun v => by omega
    have := sum_le_sum (s := univ) (fun v _ => hle v)
    rw [sum_add_distrib, sum_add_distrib] at this
    rw [card_T]
    omega
  -- Points away from the copies of `C` have no extra.
  have away : ∀ P1 P2 v, (∀ p ∈ pat T v, p ∉ Rpos) →
      (pat T v).card - (cnt (fam L1 P1) (pat T v) + cnt (fam L2 P2) (pat T v)) = 0 := by
    intro P1 P2 v hv
    have := D1 _ (hind v) hv
    have := cnt_mono L1 P1 (pat T v)
    have := cnt_mono L2 P2 (pat T v)
    omega
  -- Two vertices at positions of `C` that are not neighbours have the same point.
  have hsame : ∀ u ∈ T, ∀ w ∈ T, u.1 ∈ Rpos → w.1 ∈ Rpos → near u.1 w.1 = false → u.2 = w.2 := by
    intro u hu w hw hur hwr hn
    by_contra hne
    have := h2 u hu w hw (fun h => hne (congrArg Prod.snd h)) hn
    rw [hC _ (h3 u hu hur) _ (h3 w hw hwr) hne] at this; cases this
  have hRnear : ∀ p ∈ Rpos, ∀ q ∈ Rpos, near p q = true → (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) := by
    decide
  by_cases hex : ∃ u ∈ T, u.1 ∈ Rpos
  swap
  · apply core ∅ ∅
    rw [sum_eq_zero]
    · omega
    · intro v _
      apply away
      intro p hp hpR
      exact hex ⟨(p, v), mem_pat.mp hp, hpR⟩
  obtain ⟨u0, hu0, hu0R⟩ := hex
  by_cases hone : ∀ u ∈ T, u.1 ∈ Rpos → u.2 = u0.2
  · apply core (pat T u0.2) (pat T u0.2)
    rw [sum_eq_single u0.2]
    · have := D2 _ (hind u0.2); omega
    · intro v _ hvc
      apply away
      intro p hp hpR
      exact hvc (hone _ (mem_pat.mp hp) hpR)
    · simp
  · -- Two points, at positions 3 and 4.
    push Not at hone
    obtain ⟨w, hw, hwR, hwne⟩ := hone
    have hn : near u0.1 w.1 = true := by
      cases h : near u0.1 w.1
      · exact absurd (hsame u0 hu0 w hw hu0R hwR h) (Ne.symm hwne)
      · rfl
    obtain ⟨y3, hy3, y4, hy4, h3y, h4y, hne⟩ : ∃ y3 ∈ T, ∃ y4 ∈ T, y3.1 = 3 ∧ y4.1 = 4 ∧ y3.2 ≠ y4.2 := by
      rcases hRnear _ hu0R _ hwR hn with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨u0, hu0, w, hw, ha, hb, Ne.symm hwne⟩
      · exact ⟨w, hw, u0, hu0, hb, ha, hwne⟩
    have h3R : (3 : Fin 7) ∈ Rpos := by decide
    have h4R : (4 : Fin 7) ∈ Rpos := by decide
    have h0R : (0 : Fin 7) ∈ Rpos := by decide
    have at3 : ∀ x, ((3 : Fin 7), x) ∈ T → x = y3.2 := fun x hx =>
      hsame _ hx _ hy3 h3R (by rw [h3y]; exact h3R) (by rw [h3y]; exact (by decide : near 3 3 = false))
    have at4 : ∀ x, ((4 : Fin 7), x) ∈ T → x = y4.2 := fun x hx =>
      hsame _ hx _ hy4 h4R (by rw [h4y]; exact h4R) (by rw [h4y]; exact (by decide : near 4 4 = false))
    have at0 : ∀ x, ((0 : Fin 7), x) ∉ T := by
      intro x hx
      have e3 := hsame _ hx _ hy3 h0R (by rw [h3y]; exact h3R) (by rw [h3y]; exact (by decide : near 0 3 = false))
      have e4 := hsame _ hx _ hy4 h0R (by rw [h4y]; exact h4R) (by rw [h4y]; exact (by decide : near 0 4 = false))
      exact hne (e3.symm.trans e4)
    have hR : ∀ u ∈ T, u.1 ∈ Rpos → u.2 = y3.2 ∨ u.2 = y4.2 := by
      rintro ⟨p, x⟩ hu hp
      simp only [Rpos, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact absurd hu (at0 x)
      · exact Or.inl (at3 x hu)
      · exact Or.inr (at4 x hu)
    apply core (pat T y3.2) (pat T y4.2)
    rw [Fintype.sum_eq_add y3.2 y4.2 hne]
    · have hP3 : (3 : Fin 7) ∈ pat T y3.2 := mem_pat.mpr (by rw [← h3y]; exact hy3)
      have hP4 : (4 : Fin 7) ∈ pat T y4.2 := mem_pat.mpr (by rw [← h4y]; exact hy4)
      have n0P : (0 : Fin 7) ∉ pat T y3.2 := fun h => at0 _ (mem_pat.mp h)
      have n0Q : (0 : Fin 7) ∉ pat T y4.2 := fun h => at0 _ (mem_pat.mp h)
      have n4P : (4 : Fin 7) ∉ pat T y3.2 := fun h => hne (at4 _ (mem_pat.mp h))
      have n3Q : (3 : Fin 7) ∉ pat T y4.2 := fun h => hne (at3 _ (mem_pat.mp h)).symm
      have hcross : ∀ p ∈ pat T y3.2, ∀ q ∈ pat T y4.2, near p q = true := by
        intro p hp q hq
        cases h : near p q
        · exfalso
          have := h2 (p, y3.2) (mem_pat.mp hp) (q, y4.2) (mem_pat.mp hq) (fun h' => hne (Prod.ext_iff.mp h').2) h
          rw [hC _ (h3 y3 hy3 (by rw [h3y]; exact h3R)) _ (h3 y4 hy4 (by rw [h4y]; exact h4R)) hne]
            at this
          cases this
        · rfl
      have := D3 (pat T y3.2) (pat T y4.2) (by
        simp only [hyp3, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨hind _, hind _⟩, hP3⟩, hP4⟩, n0P⟩, n0Q⟩, n4P⟩, n3Q⟩, hcross⟩)
      show (pat T y3.2).card - (cnt (fam L1 (pat T y3.2)) (pat T y3.2) +
          cnt (fam L2 (pat T y4.2)) (pat T y3.2)) + ((pat T y4.2).card -
          (cnt (fam L1 (pat T y3.2)) (pat T y4.2) + cnt (fam L2 (pat T y4.2)) (pat T y4.2))) ≤ 1
      exact this
    · rintro v ⟨hv3, hv4⟩
      apply away
      intro p hp hpR
      rcases hR _ (mem_pat.mp hp) hpR with h | h
      · exact hv3 h
      · exact hv4 h

/-! ### The glued graph -/

variable {c : ℕ} (Q : Fin c → Fin n)

/-- Four copies of `G` and three copies of `C`. -/
abbrev W (n c : ℕ) := (Fin 4 × Fin n) ⊕ (Fin 3 × Fin c)

def posL : Fin 4 → Fin 7 := ![1, 2, 5, 6]
def posR : Fin 3 → Fin 7 := ![0, 3, 4]

def pos : W n c → Fin 7
  | .inl u => posL u.1
  | .inr u => posR u.1

def pt : W n c → Fin n
  | .inl u => u.2
  | .inr u => Q u.2

/-- Red adjacency of the glued graph. -/
def gadj (u w : W n c) : Bool :=
  if near (pos u) (pos w) then decide (pt Q u = pt Q w) else G (pt Q u) (pt Q w)

theorem posL_inj : ∀ i i' : Fin 4, posL i = posL i' → i = i' := by decide
theorem posR_inj : ∀ j j' : Fin 3, posR j = posR j' → j = j' := by decide
theorem posL_ne_posR : ∀ i j, posL i ≠ posR j := by decide
theorem posL_notR : ∀ i, posL i ∉ Rpos := by decide

theorem pp_inj (hQ : Function.Injective Q) {u w : W n c} (h1 : pos u = pos w)
    (h2 : pt Q u = pt Q w) : u = w := by
  rcases u with ⟨i, x⟩ | ⟨j, y⟩ <;> rcases w with ⟨i', x'⟩ | ⟨j', y'⟩
  · simp only [pos, pt] at h1 h2; rw [posL_inj _ _ h1, h2]
  · exact absurd h1 (posL_ne_posR _ _)
  · exact absurd h1.symm (posL_ne_posR _ _)
  · simp only [pos, pt] at h1 h2; rw [posR_inj _ _ h1, hQ h2]

theorem gadj_irr (hG : IsSymmIrr n G) (u : W n c) : gadj G Q u u = false := by
  simp only [gadj, near_self]; exact hG.1 _

theorem gadj_symm (hG : IsSymmIrr n G) (u w : W n c) : gadj G Q u w = gadj G Q w u := by
  simp only [gadj, near_symm (pos u) (pos w)]
  split
  · by_cases h : pt Q u = pt Q w <;> simp [h, eq_comm]
  · exact hG.2 _ _

/-- The pairs (position, point) of a family of vertices. -/
def tab {K : ℕ} (f : Fin K → W n c) : Finset (Fin 7 × Fin n) :=
  univ.image (fun i => (pos (f i), pt Q (f i)))

theorem tab_card (hQ : Function.Injective Q) {K : ℕ} (f : Fin K → W n c)
    (hinj : ∀ i j, i ≠ j → f i ≠ f j) : (tab Q f).card = K := by
  rw [tab, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j h
  by_contra hij
  exact hinj i j hij (pp_inj Q hQ (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem tab_pair {K : ℕ} (f : Fin K → W n c) {u w : Fin 7 × Fin n} (hu : u ∈ tab Q f)
    (hw : w ∈ tab Q f) (huw : u ≠ w) : ∃ i j, i ≠ j ∧ u = (pos (f i), pt Q (f i)) ∧
      w = (pos (f j), pt Q (f j)) := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp hu
  obtain ⟨j, -, rfl⟩ := mem_image.mp hw
  exact ⟨i, j, fun h => huw (by rw [h]), rfl, rfl⟩

theorem no_red {k : ℕ} (hk : 3 ≤ k) (hG : IsSymmIrr n G) (hω : ¬ HasMonoClique n (k + 1) G true)
    (hQ : Function.Injective Q) (f : Fin (k + 2) → W n c) (hinj : ∀ i j, i ≠ j → f i ≠ f j)
    (hr : ∀ i j, i ≠ j → gadj G Q (f i) (f j) = true) : False := by
  have hb := clique_bound G hk hG hω (tab Q f)
    (by
      intro u hu w hw huw hn
      obtain ⟨i, j, hij, rfl, rfl⟩ := tab_pair Q f hu hw huw
      have := hr i j hij
      simp only [gadj] at this hn
      rw [ite_eq_left_of_eq_true _ _ (eq_true hn)] at this
      exact of_decide_eq_true this)
    (by
      intro u hu w hw huw hn
      obtain ⟨i, j, hij, rfl, rfl⟩ := tab_pair Q f hu hw huw
      have := hr i j hij
      simp only [gadj] at this hn
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hn]; decide))] at this
      exact this)
  rw [tab_card Q hQ f hinj] at hb
  omega

theorem no_blue {a : ℕ} (hα : ¬ HasMonoClique n (a + 1) G false)
    (hQ : Function.Injective Q) (hQc : ∀ i j, i ≠ j → G (Q i) (Q j) = true)
    (f : Fin (2 * a + 2) → W n c) (hinj : ∀ i j, i ≠ j → f i ≠ f j)
    (hb : ∀ i j, i ≠ j → gadj G Q (f i) (f j) = false) : False := by
  have hbd := indep_bound G (univ.image Q) hα
    (by
      intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy
      exact hQc i j (fun h => hxy (by rw [h])))
    (tab Q f)
    (by
      intro u hu w hw huw hn
      obtain ⟨i, j, hij, rfl, rfl⟩ := tab_pair Q f hu hw huw
      have := hb i j hij
      simp only [gadj] at this hn
      rw [ite_eq_left_of_eq_true _ _ (eq_true hn)] at this
      exact of_decide_eq_false this)
    (by
      intro u hu w hw huw hn
      obtain ⟨i, j, hij, rfl, rfl⟩ := tab_pair Q f hu hw huw
      have := hb i j hij
      simp only [gadj] at this hn
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hn]; decide))] at this
      exact this)
    (by
      intro u hu hR
      obtain ⟨i, -, rfl⟩ := mem_image.mp hu
      rcases hfi : f i with ⟨i', x⟩ | ⟨j', y⟩
      · rw [hfi] at hR; exact absurd hR (posL_notR i')
      · simp only [pt]; exact mem_image_of_mem Q (mem_univ y))
  rw [tab_card Q hQ f hinj] at hbd
  omega

/-- The glued graph on `Fin (4n + 3c)`. -/
def equivW (n c : ℕ) : Fin (4 * n + 3 * c) ≃ W n c :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

/-- `R(k + 2, 2a + 2) > 4n + 3c`. -/
theorem lowerBound_hept {k a : ℕ} (hk : 3 ≤ k) (hG : IsSymmIrr n G)
    (hω : ¬ HasMonoClique n (k + 1) G true) (hα : ¬ HasMonoClique n (a + 1) G false)
    (hQ : Function.Injective Q) (hQc : ∀ i j, i ≠ j → G (Q i) (Q j) = true) :
    LeapsInBounds.Ramsey.LowerBound (k + 2) (2 * a + 2) (4 * n + 3 * c + 1) := by
  let e := equivW n c
  have hsym : IsSymmIrr (4 * n + 3 * c) (fun x y => gadj G Q (e x) (e y)) :=
    ⟨fun x => gadj_irr G Q hG (e x), fun x y => gadj_symm G Q hG (e x) (e y)⟩
  refine lowerBound_of_ramsey _ hsym ?_ ?_
  · rintro ⟨f, hi, hr⟩
    exact no_red G Q hk hG hω hQ (fun i => e (f i)) (fun i j h he => hi i j h (e.injective he)) hr
  · rintro ⟨f, hi, hb⟩
    exact no_blue G Q hα hQ hQc (fun i => e (f i)) (fun i j h he => hi i j h (e.injective he)) hb


/-! ### Swapping the colours -/

/-- The other colour, as a red adjacency. -/
def swapAdj {N : ℕ} (adj : Fin N → Fin N → Bool) (u v : Fin N) : Bool := decide (u ≠ v) && !adj u v

theorem swap_symmIrr {N : ℕ} {adj : Fin N → Fin N → Bool} (h : IsSymmIrr N adj) :
    IsSymmIrr N (swapAdj adj) :=
  ⟨fun u => by simp [swapAdj], fun u v => by simp only [swapAdj, h.2 u v, ne_comm]⟩

theorem swap_noMono {N k : ℕ} {adj : Fin N → Fin N → Bool} {val : Bool}
    (h : ¬ HasMonoClique N k adj val) : ¬ HasMonoClique N k (swapAdj adj) (!val) := by
  rintro ⟨f, hi, hv⟩
  refine h ⟨f, hi, fun i j hij => ?_⟩
  have := hv i j hij
  simp only [swapAdj, ne_eq, hi i j hij, not_false_eq_true, decide_true, Bool.true_and,
    Bool.not_inj_iff] at this
  exact this

end

end LeapsInBounds.Proofs.RamseyHept
