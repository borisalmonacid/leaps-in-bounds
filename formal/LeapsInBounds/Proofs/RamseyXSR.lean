import LeapsInBounds.Proofs.RamseyTwin.CertCore
import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# A special case of Theorem 3 of Xu, Shao and Radziszowski

Xu, Shao and Radziszowski (SIAM J. Discrete Math. 25, 2011), Theorem 3, with `H = M = K_(k-1)` and
`t = 2`, gives `R(k, s+1) ≥ R(k, s) + 2k - 2`. This file proves a general form of that construction.

Let `G` on `n` vertices have no red `K_(K+2)` and no blue `K_s`, and let `Q : Fin m → Fin n` be a red
clique of `G`. Add vertices `v_j` and `w_i` for `i, j < m`:
- the `v_j` form a red clique, and `v_j` is joined to `Q j` only, in `G`;
- the `w_i` are joined among themselves by a graph `W` with no red `K_K` and no blue `K_3`;
- `v_j` and `w_i` are joined when `i ≠ j`;
- `w_i` is joined to the red neighbours of `Q i` in `G`.

The new graph on `n + 2m` vertices has no red `K_(K+2)` and no blue `K_(s+1)`.
-/

namespace LeapsInBounds.Proofs.RamseyXSR

open LeapsInBounds.Proofs.RamseyTwin

/-- The vertices: `G`, then the `v_j`, then the `w_i`. -/
abbrev V (n m : Nat) := Fin n ⊕ (Fin m ⊕ Fin m)

section

variable {n m : Nat} (G : Fin n → Fin n → Bool) (Q : Fin m → Fin n) (W : Fin m → Fin m → Bool)

/-- Red adjacency (`true`) of the new graph. -/
def fadj : V n m → V n m → Bool
  | .inl x, .inl y => G x y
  | .inl x, .inr (.inl j) => decide (x = Q j)
  | .inl x, .inr (.inr i) => G (Q i) x
  | .inr (.inl j), .inl x => decide (x = Q j)
  | .inr (.inl j), .inr (.inl j') => decide (j ≠ j')
  | .inr (.inl j), .inr (.inr i) => decide (j ≠ i)
  | .inr (.inr i), .inl x => G (Q i) x
  | .inr (.inr i), .inr (.inl j) => decide (j ≠ i)
  | .inr (.inr i), .inr (.inr i') => W i i'

/-- Sends `v_j` and `w_j` to `Q j`. -/
def proj : V n m → Fin n
  | .inl x => x
  | .inr (.inl j) => Q j
  | .inr (.inr i) => Q i

variable {G Q W}
variable (hG : IsSymmIrr n G) (hW : IsSymmIrr m W)
  (hQ : ∀ i j : Fin m, i ≠ j → G (Q i) (Q j) = true)

include hG hW in
theorem fadj_isSymmIrr : ∀ (u v : V n m), fadj G Q W u u = false ∧ fadj G Q W u v = fadj G Q W v u := by
  intro u v
  refine ⟨?_, ?_⟩
  · rcases u with x | j | i
    · exact hG.1 x
    · simp [fadj]
    · exact hW.1 i
  · rcases u with x | j | i <;> rcases v with y | j' | i'
    · exact hG.2 x y
    · rfl
    · rfl
    · rfl
    · simp only [fadj]; by_cases h : j = j' <;> simp [h, eq_comm]
    · rfl
    · rfl
    · rfl
    · exact hW.2 i i'

include hG in
theorem ne_of_red {x y : Fin n} (h : G x y = true) : x ≠ y := by
  rintro rfl; rw [hG.1 x] at h; cases h

include hG hW hQ in
/-- No red `K_(K+2)`. -/
theorem no_red {K : Nat} (hGr : ¬ HasMonoClique n (K + 2) G true)
    (hWr : ¬ HasMonoClique m K W true) (f : Fin (K + 2) → V n m)
    (hinj : ∀ a b, a ≠ b → f a ≠ f b)
    (hred : ∀ a b, a ≠ b → fadj G Q W (f a) (f b) = true) : False := by
  by_cases hmix : ∃ a b x j, f a = .inl x ∧ f b = .inr (.inl j)
  · obtain ⟨a, b, x, j, ha, hb⟩ := hmix
    have hab : a ≠ b := by
      rintro rfl; rw [ha] at hb; cases hb
    have hx : x = Q j := by
      have h := hred a b hab; rw [ha, hb] at h; simpa [fadj] using h
    have hw : ∀ c, c ≠ a → c ≠ b → ∃ i, f c = .inr (.inr i) := by
      intro c hca hcb
      rcases hfc : f c with y | j' | i
      · exfalso
        have h := hred c b hcb; rw [hfc, hb] at h
        have hy : y = Q j := by simpa [fadj] using h
        exact hinj c a hca (by rw [hfc, ha, hy, hx])
      · exfalso
        have h := hred a c (Ne.symm hca); rw [ha, hfc] at h
        have hx' : x = Q j' := by simpa [fadj] using h
        have hjj : j' = j := by
          by_contra hne
          exact ne_of_red hG (hQ j' j hne) (by rw [← hx', ← hx])
        exact hinj c b hcb (by rw [hfc, hb, hjj])
      · exact ⟨i, rfl⟩
    obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hab.symm
    let idx : Fin K → Fin (K + 2) := fun c => a.succAbove (b'.succAbove c)
    have hia : ∀ c, idx c ≠ a := fun c => Fin.succAbove_ne a _
    have hib : ∀ c, idx c ≠ b := fun c h =>
      Fin.succAbove_ne b' c (Fin.succAbove_right_injective (h.trans hb'.symm))
    have hinjI : ∀ c d, c ≠ d → idx c ≠ idx d := fun c d hcd h =>
      hcd (Fin.succAbove_right_injective (Fin.succAbove_right_injective h))
    have hex : ∀ c, ∃ i, f (idx c) = .inr (.inr i) := fun c => hw _ (hia c) (hib c)
    let g : Fin K → Fin m := fun c => Classical.choose (hex c)
    have hg : ∀ c, f (idx c) = .inr (.inr (g c)) := fun c => Classical.choose_spec (hex c)
    refine hWr ⟨g, fun c d hcd h => hinj _ _ (hinjI c d hcd) (by rw [hg, hg, h]), ?_⟩
    intro c d hcd
    have h := hred _ _ (hinjI c d hcd)
    rw [hg, hg] at h
    exact h
  · have hmix' : ∀ a b x j, f a = .inl x → f b ≠ .inr (.inl j) := by
      intro a b x j ha hb; exact hmix ⟨a, b, x, j, ha, hb⟩
    apply hGr
    have key : ∀ a b, a ≠ b → G (proj Q (f a)) (proj Q (f b)) = true := by
      intro a b hab
      have h := hred a b hab
      rcases hfa : f a with x | j | i <;> rcases hfb : f b with y | j' | i' <;>
        rw [hfa, hfb] at h
      · exact h
      · exact absurd hfb (hmix' a b x j' hfa)
      · simp only [fadj] at h; simp only [proj]; rw [hG.2]; exact h
      · exact absurd hfa (hmix' b a y j hfb)
      · simp only [fadj, decide_eq_true_eq] at h; exact hQ j j' h
      · simp only [fadj, decide_eq_true_eq] at h; exact hQ j i' h
      · simp only [fadj] at h; exact h
      · simp only [fadj, decide_eq_true_eq] at h; exact hQ i j' (Ne.symm h)
      · simp only [fadj] at h
        refine hQ i i' ?_
        rintro rfl; rw [hW.1 i] at h; cases h
    exact ⟨fun a => proj Q (f a), fun a b hab => ne_of_red hG (key a b hab), key⟩

include hG hW hQ in
/-- No blue `K_(s+1)`. -/
theorem no_blue {s : Nat} (hGb : ¬ HasMonoClique n s G false)
    (hWb : ¬ HasMonoClique m 3 W false) (f : Fin (s + 1) → V n m)
    (hinj : ∀ a b, a ≠ b → f a ≠ f b)
    (hblue : ∀ a b, a ≠ b → fadj G Q W (f a) (f b) = false) : False := by
  have rm : ∀ p : Fin (s + 1), (∀ c d, c ≠ p → d ≠ p → c ≠ d →
      G (proj Q (f c)) (proj Q (f d)) = false ∧ proj Q (f c) ≠ proj Q (f d)) → False := by
    intro p hp
    have hp' : ∀ c d : Fin s, c ≠ d → G (proj Q (f (p.succAbove c))) (proj Q (f (p.succAbove d))) = false ∧
        proj Q (f (p.succAbove c)) ≠ proj Q (f (p.succAbove d)) := fun c d hcd =>
      hp _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
        (fun h => hcd (Fin.succAbove_right_injective h))
    exact hGb ⟨fun c => proj Q (f (p.succAbove c)), fun c d hcd => (hp' c d hcd).2,
      fun c d hcd => (hp' c d hcd).1⟩
  have inl_inl : ∀ c d x y, c ≠ d → f c = .inl x → f d = .inl y → G x y = false ∧ x ≠ y := by
    intro c d x y hcd hc hd
    have h := hblue c d hcd; rw [hc, hd] at h
    exact ⟨h, fun hxy => hinj c d hcd (by rw [hc, hd, hxy])⟩
  by_cases hv : ∃ p j, f p = .inr (.inl j)
  · -- Remove the `v_j`: the rest are vertices of `G` other than `Q j`, and maybe `w_j`.
    obtain ⟨p, j, hp⟩ := hv
    have cls : ∀ c, c ≠ p → (∃ x, f c = .inl x ∧ x ≠ Q j) ∨ f c = .inr (.inr j) := by
      intro c hc
      have h := hblue c p hc
      rcases hfc : f c with x | j' | i <;> rw [hfc, hp] at h
      · left; exact ⟨x, rfl, by simpa [fadj] using h⟩
      · exfalso
        have hjj : j' = j := by simpa [fadj] using h
        exact hinj c p hc (by rw [hfc, hp, hjj])
      · right
        have hij : j = i := by simpa [fadj] using h
        rw [hij]
    apply rm p
    intro c d hc hd hcd
    have h := hblue c d hcd
    rcases cls c hc with ⟨x, hx, hxj⟩ | hwc <;> rcases cls d hd with ⟨y, hy, hyj⟩ | hwd
    · rw [hx, hy]; exact inl_inl c d x y hcd hx hy
    · rw [hx, hwd] at h ⊢; simp only [fadj] at h; simp only [proj]
      exact ⟨by rw [hG.2]; exact h, hxj⟩
    · rw [hwc, hy] at h ⊢; simp only [fadj] at h; simp only [proj]
      exact ⟨h, Ne.symm hyj⟩
    · exact absurd (hwc.trans hwd.symm) (hinj c d hcd)
  · have hv' : ∀ c j, f c ≠ .inr (.inl j) := fun c j h => hv ⟨c, j, h⟩
    by_cases hww : ∃ p q i i', p ≠ q ∧ f p = .inr (.inr i) ∧ f q = .inr (.inr i')
    · -- Two `w`s: remove one of them.
      obtain ⟨p, q, i, i', hpq, hp, hq⟩ := hww
      have cls : ∀ c, c ≠ q → (∃ x, f c = .inl x ∧ G (Q i') x = false) ∨
          (∃ a, f c = .inr (.inr a) ∧ a ≠ i') := by
        intro c hc
        have h := hblue c q hc
        rcases hfc : f c with x | j | a <;> rw [hfc, hq] at h
        · left; exact ⟨x, rfl, h⟩
        · exact absurd hfc (hv' c j)
        · right; refine ⟨a, rfl, ?_⟩
          rintro rfl; exact hinj c q hc (by rw [hfc, hq])
      have inl_w : ∀ c d x a, c ≠ d → f c = .inl x → G (Q i') x = false → f d = .inr (.inr a) →
          a ≠ i' → G x (Q a) = false ∧ x ≠ Q a := by
        intro c d x a hcd hc hxi hd hai
        have h := hblue c d hcd; rw [hc, hd] at h; simp only [fadj] at h
        refine ⟨by rw [hG.2]; exact h, ?_⟩
        rintro rfl
        rw [hQ i' a (Ne.symm hai)] at hxi; cases hxi
      apply rm q
      intro c d hc hd hcd
      rcases cls c hc with ⟨x, hx, hxi⟩ | ⟨a, ha, hai⟩ <;>
        rcases cls d hd with ⟨y, hy, hyi⟩ | ⟨b, hb, hbi⟩
      · rw [hx, hy]; exact inl_inl c d x y hcd hx hy
      · rw [hx, hb]; exact inl_w c d x b hcd hx hxi hb hbi
      · rw [ha, hy]; simp only [proj]
        have h := inl_w d c y a (Ne.symm hcd) hy hyi ha hai
        exact ⟨by rw [hG.2]; exact h.1, Ne.symm h.2⟩
      · exfalso
        have hab : a ≠ b := by rintro rfl; exact hinj c d hcd (by rw [ha, hb])
        have e1 : W a b = false := by have h := hblue c d hcd; rw [ha, hb] at h; exact h
        have e2 : W a i' = false := by have h := hblue c q hc; rw [ha, hq] at h; exact h
        have e3 : W b i' = false := by have h := hblue d q hd; rw [hb, hq] at h; exact h
        apply hWb
        refine ⟨![a, b, i'], ?_, ?_⟩
        · intro u v huv
          fin_cases u <;> fin_cases v <;> simp at huv ⊢ <;>
            first | assumption | exact fun h => hab h.symm | exact fun h => hai h.symm | exact fun h => hbi h.symm
        · intro u v huv
          fin_cases u <;> fin_cases v <;> simp at huv ⊢ <;>
            first | assumption | rwa [hW.2]
    · -- At most one vertex is not in `G`: remove it.
      have hone : ∃ p, ∀ c, c ≠ p → ∃ x, f c = .inl x := by
        by_cases hw : ∃ p i, f p = .inr (.inr i)
        · obtain ⟨p, i, hp⟩ := hw
          refine ⟨p, fun c hc => ?_⟩
          rcases hfc : f c with x | j | a
          · exact ⟨x, rfl⟩
          · exact absurd hfc (hv' c j)
          · exact absurd ⟨c, p, a, i, hc, hfc, hp⟩ hww
        · refine ⟨0, fun c _ => ?_⟩
          rcases hfc : f c with x | j | a
          · exact ⟨x, rfl⟩
          · exact absurd hfc (hv' c j)
          · exact absurd ⟨c, a, hfc⟩ hw
      obtain ⟨p, hp⟩ := hone
      apply rm p
      intro c d hc hd hcd
      obtain ⟨x, hx⟩ := hp c hc
      obtain ⟨y, hy⟩ := hp d hd
      rw [hx, hy]; exact inl_inl c d x y hcd hx hy

/-- The new graph on `Fin (n + (m + m))`. -/
def equivV (n m : Nat) : Fin (n + (m + m)) ≃ V n m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

def adjN (G : Fin n → Fin n → Bool) (Q : Fin m → Fin n) (W : Fin m → Fin m → Bool) :
    Fin (n + (m + m)) → Fin (n + (m + m)) → Bool :=
  fun x y => fadj G Q W (equivV n m x) (equivV n m y)

include hG hW hQ in
/-- `R(K+2, s+1) > n + 2m` from `G`, `Q` and `W`. -/
theorem lowerBound {K s : Nat} (hGr : ¬ HasMonoClique n (K + 2) G true)
    (hGb : ¬ HasMonoClique n s G false) (hWr : ¬ HasMonoClique m K W true)
    (hWb : ¬ HasMonoClique m 3 W false) :
    LeapsInBounds.Ramsey.LowerBound (K + 2) (s + 1) (n + (m + m) + 1) := by
  have hsym : IsSymmIrr (n + (m + m)) (adjN G Q W) :=
    ⟨fun u => (fadj_isSymmIrr hG hW (equivV n m u) (equivV n m u)).1,
      fun u v => (fadj_isSymmIrr hG hW (equivV n m u) (equivV n m v)).2⟩
  refine lowerBound_of_ramsey (adjN G Q W) hsym ?_ ?_
  · rintro ⟨f, hi, hr⟩
    exact no_red hG hW hQ hGr hWr (fun a => equivV n m (f a))
      (fun a b hab h => hi a b hab ((equivV n m).injective h)) hr
  · rintro ⟨f, hi, hb⟩
    exact no_blue hG hW hQ hGb hWb (fun a => equivV n m (f a))
      (fun a b hab h => hi a b hab ((equivV n m).injective h)) hb

end

end LeapsInBounds.Proofs.RamseyXSR
