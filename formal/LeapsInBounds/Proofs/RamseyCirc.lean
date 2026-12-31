import LeapsInBounds.Proofs.RamseyTwin.CertCore
import LeapsInBounds.Proofs.Ramsey513.Core

/-!
# RamseyCirc — Monochromatic Cliques of Circulant Colorings, From One Neighborhood

In the coloring of `K_n` where `u, v` get color `c ((v - u) mod n)`, translations preserve
colors, so a monochromatic `K_(k+1)` can be moved to one containing vertex `0`. Its other `k`
vertices are then differences `d ≠ 0` with `c d = val`. `reduce` turns this into a `K_k` of a
table of `M4` rows on those differences, listed as `e 0, e 1, …, e (m - 1)`: the table needs
a bit wherever two of them get color `val`. So a kernel search of that table, whose size is
the degree rather than `n`, rules out the clique.
-/

namespace LeapsInBounds.Proofs.RamseyCirc

open LeapsInBounds.Proofs.Ramsey513
open LeapsInBounds.Proofs.RamseyTwin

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

/-- The circulant coloring of `K_n` with color `c d` on differences `d`. -/
def circ (n : Nat) (c : Nat → Bool) (u v : Fin n) : Bool := c ((v.val + n - u.val) % n)

/-- Facts about arithmetic mod `n` used below; each instance is proved by `omega`. -/
structure ModFacts (n : Nat) : Prop where
  shift : ∀ a b g, a < n → b < n → g < n →
    ((b + n - g) % n + n - (a + n - g) % n) % n = (b + n - a) % n
  inj : ∀ a b g, a < n → b < n → g < n → (a + n - g) % n = (b + n - g) % n → a = b
  ne0 : ∀ a g, a < n → g < n → a ≠ g → (a + n - g) % n ≠ 0
  self : ∀ a, a < n → (a + n - a) % n = 0
  swap : ∀ a b, a < n → b < n → (a + n - b) % n = (n - (b + n - a) % n) % n

theorem symm_irr {n : Nat} (c : Nat → Bool) (hm : ModFacts n) (h0 : c 0 = false)
    (hs : ∀ d, d < n → c d = c ((n - d) % n)) : IsSymmIrr n (circ n c) := by
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · unfold circ; rw [hm.self _ u.isLt]; exact h0
  · unfold circ
    rw [hm.swap _ _ u.isLt v.isLt, ← hs _ (Nat.mod_lt _ (by have := u.isLt; omega))]

/-- No monochromatic `K_(k+1)` of color `val`, from a `K_k`-free table on the differences. -/
theorem reduce {n : Nat} (c : Nat → Bool) (hm : ModFacts n) (val : Bool) (k m : Nat)
    (e inv : Nat → Nat) (adj4 : Nat → Nat → M4) (full : M4)
    (hinv : ∀ d, d < n → d ≠ 0 → c d = val → inv d < m ∧ e (inv d) = d)
    (htab : ∀ i j, i < m → j < m → i ≠ j → c ((e j + n - e i) % n) = val →
      (adj4 (i / 60) (i % 60)).testBit j = true)
    (hfull : ∀ i, i < m → full.testBit i = true)
    (hno : NoCliqueM4 adj4 k full) : ¬ HasMonoClique n (k + 1) (circ n c) val := by
  rintro ⟨f, hinj, hadj⟩
  have hg := (f 0).isLt
  let h : Fin k → Nat := fun i => ((f i.succ).val + n - (f 0).val) % n
  have hne : ∀ i : Fin k, (f i.succ).val ≠ (f 0).val := fun i he =>
    hinj _ _ (Fin.succ_ne_zero i) (Fin.ext he)
  have hlt : ∀ i : Fin k, h i < n := fun i => Nat.mod_lt _ (by omega)
  have hval : ∀ i : Fin k, c (h i) = val := fun i => hadj 0 i.succ (Fin.succ_ne_zero i).symm
  have hnz : ∀ i : Fin k, h i ≠ 0 := fun i => hm.ne0 _ _ (f i.succ).isLt hg (hne i)
  have hp : ∀ i : Fin k, inv (h i) < m ∧ e (inv (h i)) = h i := fun i => hinv _ (hlt i) (hnz i) (hval i)
  refine hno (fun i => inv (h i)) (fun i => hfull _ (hp i).1) ?_ ?_
  · intro i j hij heq
    have : h i = h j := by rw [← (hp i).2, ← (hp j).2]; exact congrArg e heq
    apply hij
    apply Fin.succ_inj.mp
    by_contra hc
    exact hinj _ _ hc (Fin.ext (hm.inj _ _ _ (f i.succ).isLt (f j.succ).isLt hg this))
  · intro i j hij
    have hpij : inv (h i) ≠ inv (h j) := by
      intro heq
      have : h i = h j := by rw [← (hp i).2, ← (hp j).2]; exact congrArg e heq
      apply hij
      apply Fin.succ_inj.mp
      by_contra hc
      exact hinj _ _ hc (Fin.ext (hm.inj _ _ _ (f i.succ).isLt (f j.succ).isLt hg this))
    refine htab _ _ (hp i).1 (hp j).1 hpij ?_
    rw [(hp i).2, (hp j).2, hm.shift _ _ _ (f i.succ).isLt (f j.succ).isLt hg]
    exact hadj i.succ j.succ (fun he => hij (Fin.succ_inj.mp he))

/-! ### The hypotheses of `reduce` and `symm_irr` from finite checks -/

theorem hinv_of {n m : Nat} (c : Nat → Bool) (val : Bool) (e inv : Nat → Nat)
    (h : allLt (fun d => !(d != 0 && c d == val) || (Nat.blt (inv d) m && e (inv d) == d)) n = true) :
    ∀ d, d < n → d ≠ 0 → c d = val → inv d < m ∧ e (inv d) = d := by
  intro d hd h0 hc
  have := allLt_sound _ n h d hd
  have h1 : (d != 0 && c d == val) = true := by simp [h0, hc]
  rw [h1] at this
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at this
  exact this

theorem htab_of {n m : Nat} (c : Nat → Bool) (val : Bool) (e : Nat → Nat) (adj4 : Nat → Nat → M4)
    (h : allLt (fun i => allLt (fun j => !(i != j && c ((e j + n - e i) % n) == val) ||
      (adj4 (i / 60) (i % 60)).testBit j) m) m = true) :
    ∀ i j, i < m → j < m → i ≠ j → c ((e j + n - e i) % n) = val →
      (adj4 (i / 60) (i % 60)).testBit j = true := by
  intro i j hi hj hij hc
  have := allLt_sound _ m (allLt_sound _ m h i hi) j hj
  have h1 : (i != j && c ((e j + n - e i) % n) == val) = true := by simp [hij, hc]
  rw [h1] at this
  simpa using this

theorem hfull_of {m : Nat} (full : M4) (h : allLt (fun i => full.testBit i) m = true) :
    ∀ i, i < m → full.testBit i = true := allLt_sound _ m h

theorem hs_of {n : Nat} (c : Nat → Bool) (h : allLt (fun d => c d == c ((n - d) % n)) n = true) :
    ∀ d, d < n → c d = c ((n - d) % n) := by
  intro d hd
  have := allLt_sound _ n h d hd
  simpa using this

end LeapsInBounds.Proofs.RamseyCirc
