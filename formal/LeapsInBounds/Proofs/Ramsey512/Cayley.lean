import LeapsInBounds.Proofs.Ramsey512.Props

/-!
# Ramsey512.Cayley — Translations of `Z16 × Z2 × Z7` Are Automorphisms

Vertex `v < 224` is the group element `(v / 14, v / 7 % 2, v % 7)` of `Z16 × Z2 × Z7`, and
`sub v u` is `v - u`. The kernel checks that both rows of every vertex `u` are the rows of
vertex `0` translated by `u`, so a monochromatic clique can be moved to one containing vertex
`0`, whose other vertices lie in the row of `0`.
-/

set_option maxRecDepth 200000

namespace LeapsInBounds.Proofs.Ramsey512

open LeapsInBounds.Proofs.Ramsey513

/-- `x - g` in `Z16 × Z2 × Z7`. -/
def sub (x g : Nat) : Nat :=
  ((x / 14 + 16 - g / 14) % 16) * 14 + ((x / 7 % 2 + 2 - g / 7 % 2) % 2) * 7 +
    (x % 7 + 7 - g % 7) % 7

/-- The element with coordinates `(a, b, c)`. -/
def enc (a b c : Nat) : Nat := a * 14 + b * 7 + c

theorem enc_lt (a b c : Nat) (ha : a < 16) (hb : b < 2) (hc : c < 7) : enc a b c < 224 := by
  unfold enc; omega

theorem enc_div14 (a b c : Nat) (hb : b < 2) (hc : c < 7) : enc a b c / 14 = a := by
  unfold enc; omega

theorem enc_mid (a b c : Nat) (hb : b < 2) (hc : c < 7) : enc a b c / 7 % 2 = b := by
  unfold enc; omega

theorem enc_mod7 (a b c : Nat) (hc : c < 7) : enc a b c % 7 = c := by
  unfold enc; omega

theorem enc_self (x : Nat) : enc (x / 14) (x / 7 % 2) (x % 7) = x := by
  unfold enc; omega

theorem sub_eq (x g : Nat) :
    sub x g = enc ((x / 14 + 16 - g / 14) % 16) ((x / 7 % 2 + 2 - g / 7 % 2) % 2) ((x % 7 + 7 - g % 7) % 7) := rfl

theorem sub_lt (x g : Nat) : sub x g < 224 :=
  enc_lt _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem sub_div14 (x g : Nat) : sub x g / 14 = (x / 14 + 16 - g / 14) % 16 :=
  enc_div14 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem sub_mid (x g : Nat) : sub x g / 7 % 2 = (x / 7 % 2 + 2 - g / 7 % 2) % 2 :=
  enc_mid _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem sub_mod7 (x g : Nat) : sub x g % 7 = (x % 7 + 7 - g % 7) % 7 :=
  enc_mod7 _ _ _ (Nat.mod_lt _ (by omega))

private theorem cyc16 : ∀ a b c : Fin 16,
    ((a.val + 16 - c.val) % 16 + 16 - (b.val + 16 - c.val) % 16) % 16 = (a.val + 16 - b.val) % 16 := by
  decide
private theorem cyc2 : ∀ a b c : Fin 2,
    ((a.val + 2 - c.val) % 2 + 2 - (b.val + 2 - c.val) % 2) % 2 = (a.val + 2 - b.val) % 2 := by
  decide
private theorem cyc7 : ∀ a b c : Fin 7,
    ((a.val + 7 - c.val) % 7 + 7 - (b.val + 7 - c.val) % 7) % 7 = (a.val + 7 - b.val) % 7 := by
  decide

private theorem inj16 : ∀ a b c : Fin 16, (a.val + 16 - c.val) % 16 = (b.val + 16 - c.val) % 16 → a = b := by
  decide
private theorem inj2 : ∀ a b c : Fin 2, (a.val + 2 - c.val) % 2 = (b.val + 2 - c.val) % 2 → a = b := by
  decide
private theorem inj7 : ∀ a b c : Fin 7, (a.val + 7 - c.val) % 7 = (b.val + 7 - c.val) % 7 → a = b := by
  decide

theorem sub_inj (x y g : Nat) (hx : x < 224) (hy : y < 224) (hg : g < 224) (h : sub x g = sub y g) :
    x = y := by
  have ha := inj16 ⟨x / 14, by omega⟩ ⟨y / 14, by omega⟩ ⟨g / 14, by omega⟩
    (by rw [← sub_div14, ← sub_div14, h])
  have hb := inj2 ⟨x / 7 % 2, by omega⟩ ⟨y / 7 % 2, by omega⟩ ⟨g / 7 % 2, by omega⟩
    (by rw [← sub_mid, ← sub_mid, h])
  have hc := inj7 ⟨x % 7, by omega⟩ ⟨y % 7, by omega⟩ ⟨g % 7, by omega⟩
    (by rw [← sub_mod7, ← sub_mod7, h])
  have h1 : x / 14 = y / 14 := congrArg Fin.val ha
  have h2 : x / 7 % 2 = y / 7 % 2 := congrArg Fin.val hb
  have h3 : x % 7 = y % 7 := congrArg Fin.val hc
  omega

theorem sub_sub (u v g : Nat) (hu : u < 224) (hv : v < 224) (hg : g < 224) :
    sub (sub v g) (sub u g) = sub v u := by
  rw [sub_eq (sub v g), sub_eq v u, sub_div14, sub_div14, sub_mid, sub_mid, sub_mod7, sub_mod7,
    cyc16 ⟨v / 14, by omega⟩ ⟨u / 14, by omega⟩ ⟨g / 14, by omega⟩,
    cyc2 ⟨v / 7 % 2, by omega⟩ ⟨u / 7 % 2, by omega⟩ ⟨g / 7 % 2, by omega⟩,
    cyc7 ⟨v % 7, by omega⟩ ⟨u % 7, by omega⟩ ⟨g % 7, by omega⟩]

def cayOk (u v : Nat) : Bool :=
  ((R u).testBit v == (R 0).testBit (sub v u)) && ((B u).testBit v == (B 0).testBit (sub v u))

theorem cay_0 : allLt (fun u => allLt (cayOk u) 224) 56 = true := by decide +kernel
theorem cay_1 : allLt (fun u => allLt (cayOk (u + 56)) 224) 56 = true := by decide +kernel
theorem cay_2 : allLt (fun u => allLt (cayOk (u + 112)) 224) 56 = true := by decide +kernel
theorem cay_3 : allLt (fun u => allLt (cayOk (u + 168)) 224) 56 = true := by decide +kernel

theorem cayOk_all (u v : Nat) (hu : u < 224) (hv : v < 224) : cayOk u v = true := by
  have hrow : allLt (cayOk u) 224 = true := by
    if h0 : u < 56 then exact allLt_sound _ 56 cay_0 u h0
    else if h1 : u < 112 then
      have := allLt_sound _ 56 cay_1 (u - 56) (by omega)
      simpa [show u - 56 + 56 = u by omega] using this
    else if h2 : u < 168 then
      have := allLt_sound _ 56 cay_2 (u - 112) (by omega)
      simpa [show u - 112 + 112 = u by omega] using this
    else
      have := allLt_sound _ 56 cay_3 (u - 168) (by omega)
      simpa [show u - 168 + 168 = u by omega] using this
  exact allLt_sound _ 224 hrow v hv

theorem cayR (u v : Nat) (hu : u < 224) (hv : v < 224) :
    (rowR4 (u / 60) (u % 60)).testBit v = (rowR4 0 0).testBit (sub v u) := by
  have h := cayOk_all u v hu hv
  simp only [cayOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem cayB (u v : Nat) (hu : u < 224) (hv : v < 224) :
    (rowB4 (u / 60) (u % 60)).testBit v = (rowB4 0 0).testBit (sub v u) := by
  have h := cayOk_all u v hu hv
  simp only [cayOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- A `K_(k+1)` of `adj4` on the vertices below 224 gives a `K_k` in the row of vertex `0`. -/
theorem reduce (adj4 : Nat → Nat → M4)
    (hcay : ∀ u v, u < 224 → v < 224 →
      (adj4 (u / 60) (u % 60)).testBit v = (adj4 0 0).testBit (sub v u))
    (k : Nat) (hno : NoCliqueM4 adj4 k (adj4 0 0)) (f : Fin (k + 1) → Nat)
    (hlt : ∀ i, f i < 224) (hinj : ∀ i j, i ≠ j → f i ≠ f j)
    (hadj : ∀ i j, i ≠ j → (adj4 (f i / 60) (f i % 60)).testBit (f j) = true) : False := by
  refine hno (fun i => sub (f i.succ) (f 0)) ?_ ?_ ?_
  · intro i
    have h := hadj 0 i.succ (Fin.succ_ne_zero i).symm
    rw [hcay _ _ (hlt 0) (hlt _)] at h
    exact h
  · intro i j hij heq
    exact hinj _ _ (fun h => hij (Fin.succ_inj.mp h)) (sub_inj _ _ _ (hlt _) (hlt _) (hlt 0) heq)
  · intro i j hij
    have h := hadj i.succ j.succ (fun h => hij (Fin.succ_inj.mp h))
    show (adj4 (sub (f i.succ) (f 0) / 60) (sub (f i.succ) (f 0) % 60)).testBit
      (sub (f j.succ) (f 0)) = true
    rw [hcay _ _ (sub_lt _ _) (sub_lt _ _), sub_sub _ _ _ (hlt _) (hlt _) (hlt 0),
      ← hcay _ _ (hlt _) (hlt _)]
    exact h

end LeapsInBounds.Proofs.Ramsey512
