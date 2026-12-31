import LeapsInBounds.Proofs.RamseyCirc
import LeapsInBounds.Proofs.Ramsey513
import LeapsInBounds.Proofs.Ramsey79.E.Chain
import LeapsInBounds.Proofs.Ramsey79.N.Chain

/-!
# LeapsInBounds.Proofs.Ramsey79 — `R(7, 9) ≥ 252` and Consequences

Proves `LeapsInBounds.Ramsey.LowerBound 7 9 252` for the graph of `ramsey-7-9-lower-252.g6`,
Kuznetsov's circulant graph on Z_251: vertices `u, v` of `Z_251` are adjacent when `conn` has bit `(v - u) mod 251`.
By `RamseyCirc.reduce` it is enough that the 114 neighbors of `0` have no `K_6` and the
136 non-neighbors of `0` have no independent set of size 8; both are kernel searches
with the greedy-coloring checker `checkAuto4` of `Ramsey513.Core` (`Ramsey79.E`, `Ramsey79.N`).
-/

namespace LeapsInBounds.Proofs.Ramsey79

open LeapsInBounds.Proofs.RamseyCirc
open LeapsInBounds.Proofs.Ramsey513
open LeapsInBounds.Proofs.RamseyTwin

/-- The connection set, as a bit mask. -/
def conn : Nat := 0xb5fd1fcc5a33f8bfad017b5a00000000000005ade80b5fd1fcc5a33f8bfad0

def c (d : Nat) : Bool := conn.testBit d

/-- The neighbors of `0`, in increasing order. -/
def listE : List Nat := [4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 23, 24, 25, 26, 27, 28, 29, 32, 33, 37, 39, 40, 42, 46, 47, 50, 51, 52, 53, 54, 55, 56, 60, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 75, 83, 85, 86, 87, 88, 90, 91, 93, 95, 96, 98, 153, 155, 156, 158, 160, 161, 163, 164, 165, 166, 168, 176, 178, 179, 181, 183, 184, 185, 186, 187, 188, 189, 191, 195, 196, 197, 198, 199, 200, 201, 204, 205, 209, 211, 212, 214, 218, 219, 222, 223, 224, 225, 226, 227, 228, 232, 234, 235, 236, 237, 238, 239, 240, 242, 244, 245, 247]

/-- The non-neighbors of `0` other than `0`, in increasing order. -/
def listN : List Nat := [1, 2, 3, 5, 8, 10, 18, 20, 21, 22, 30, 31, 34, 35, 36, 38, 41, 43, 44, 45, 48, 49, 57, 58, 59, 61, 69, 71, 74, 76, 77, 78, 79, 80, 81, 82, 84, 89, 92, 94, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 154, 157, 159, 162, 167, 169, 170, 171, 172, 173, 174, 175, 177, 180, 182, 190, 192, 193, 194, 202, 203, 206, 207, 208, 210, 213, 215, 216, 217, 220, 221, 229, 230, 231, 233, 241, 243, 246, 248, 249, 250]

def eE (i : Nat) : Nat := listE.getD i 0
def invE (d : Nat) : Nat := listE.idxOf d
def eN (i : Nat) : Nat := listN.getD i 0
def invN (d : Nat) : Nat := listN.idxOf d

theorem modFacts : ModFacts 251 :=
  ⟨fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ _ => by omega, fun _ _ _ _ _ => by omega,
    fun _ _ => by omega, fun _ _ _ _ => by omega⟩

theorem no_red : ¬ HasMonoClique 251 7 (circ 251 c) true :=
  reduce c modFacts true 6 114 eE invE E.rowB4 E.full
    (hinv_of c true eE invE (by decide +kernel)) (htab_of c true eE E.rowB4 (by decide +kernel))
    (hfull_of E.full (by decide +kernel)) E.noCliqueB

theorem no_blue : ¬ HasMonoClique 251 9 (circ 251 c) false :=
  reduce c modFacts false 8 136 eN invN N.rowR4 N.full
    (hinv_of c false eN invN (by decide +kernel)) (htab_of c false eN N.rowR4 (by decide +kernel))
    (hfull_of N.full (by decide +kernel)) N.noCliqueR

/-- `R(7, 9) ≥ 252`. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 7 9 252 :=
  lowerBound_of_ramsey (circ 251 c) (symm_irr c modFacts (by decide +kernel) (hs_of c (by decide +kernel)))
    no_red no_blue

/-- `R(10, 13) ≥ 1005`, from Theorem 9 with `k = 7, l = 10`. -/
theorem lower_10_13 : LeapsInBounds.Ramsey.LowerBound 10 13 1005 := by
  obtain ⟨G, hr, hs⟩ := xu_xie_exoo_radziszowski_thm9 7 10 251 (by omega) (by omega) lower
  exact ⟨Gᶜ, hs, by simpa using hr⟩

/-- `R(10, 14) ≥ 1005`: a graph with no independent set of size 13 has none of size 14. -/
theorem lower_10_14 : LeapsInBounds.Ramsey.LowerBound 10 14 1005 := by
  obtain ⟨G, hr, hs⟩ := lower_10_13
  exact ⟨G, hr, hs.mono (by omega)⟩

end LeapsInBounds.Proofs.Ramsey79
