import LeapsInBounds.Proofs.RamseyCirc
import LeapsInBounds.Proofs.Ramsey513
import LeapsInBounds.Proofs.Ramsey89.E.Chain
import LeapsInBounds.Proofs.Ramsey89.N.Chain

/-!
# LeapsInBounds.Proofs.Ramsey89 — `R(8, 9) ≥ 329` and Consequences

Proves `LeapsInBounds.Ramsey.LowerBound 8 9 329` for the graph of `ramsey-8-9-lower-329.g6`,
Kuznetsov's circulant graph on Z_328: vertices `u, v` of `Z_328` are adjacent when `conn` has bit `(v - u) mod 328`.
By `RamseyCirc.reduce` it is enough that the 150 neighbors of `0` have no `K_7` and the
177 non-neighbors of `0` have no independent set of size 8; both are kernel searches
with the greedy-coloring checker `checkAuto4` of `Ramsey513.Core` (`Ramsey89.E`, `Ramsey89.N`).
-/

namespace LeapsInBounds.Proofs.Ramsey89

open LeapsInBounds.Proofs.RamseyCirc
open LeapsInBounds.Proofs.Ramsey513
open LeapsInBounds.Proofs.RamseyTwin

/-- The connection set, as a bit mask. -/
def conn : Nat := 0xf31a2f81bd39ebd91f458cf788d1780d288402804402804229603d1623de6345f137af397b03e8b19e

def c (d : Nat) : Bool := conn.testBit d

/-- The neighbors of `0`, in increasing order. -/
def listE : List Nat := [1, 2, 3, 4, 7, 8, 12, 13, 15, 19, 21, 22, 23, 24, 25, 32, 33, 35, 36, 37, 38, 40, 43, 44, 45, 48, 49, 50, 51, 53, 55, 56, 57, 58, 60, 61, 64, 68, 69, 70, 71, 72, 74, 78, 80, 81, 85, 86, 89, 90, 91, 92, 94, 95, 96, 97, 101, 105, 106, 108, 112, 114, 115, 116, 117, 125, 126, 128, 131, 133, 137, 142, 151, 153, 162, 166, 175, 177, 186, 191, 195, 197, 200, 202, 203, 211, 212, 213, 214, 216, 220, 222, 223, 227, 231, 232, 233, 234, 236, 237, 238, 239, 242, 243, 247, 248, 250, 254, 256, 257, 258, 259, 260, 264, 267, 268, 270, 271, 272, 273, 275, 277, 278, 279, 280, 283, 284, 285, 288, 290, 291, 292, 293, 295, 296, 303, 304, 305, 306, 307, 309, 313, 315, 316, 320, 321, 324, 325, 326, 327]

/-- The non-neighbors of `0` other than `0`, in increasing order. -/
def listN : List Nat := [5, 6, 9, 10, 11, 14, 16, 17, 18, 20, 26, 27, 28, 29, 30, 31, 34, 39, 41, 42, 46, 47, 52, 54, 59, 62, 63, 65, 66, 67, 73, 75, 76, 77, 79, 82, 83, 84, 87, 88, 93, 98, 99, 100, 102, 103, 104, 107, 109, 110, 111, 113, 118, 119, 120, 121, 122, 123, 124, 127, 129, 130, 132, 134, 135, 136, 138, 139, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 154, 155, 156, 157, 158, 159, 160, 161, 163, 164, 165, 167, 168, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 183, 184, 185, 187, 188, 189, 190, 192, 193, 194, 196, 198, 199, 201, 204, 205, 206, 207, 208, 209, 210, 215, 217, 218, 219, 221, 224, 225, 226, 228, 229, 230, 235, 240, 241, 244, 245, 246, 249, 251, 252, 253, 255, 261, 262, 263, 265, 266, 269, 274, 276, 281, 282, 286, 287, 289, 294, 297, 298, 299, 300, 301, 302, 308, 310, 311, 312, 314, 317, 318, 319, 322, 323]

def eE (i : Nat) : Nat := listE.getD i 0
def invE (d : Nat) : Nat := listE.idxOf d
def eN (i : Nat) : Nat := listN.getD i 0
def invN (d : Nat) : Nat := listN.idxOf d

theorem modFacts : ModFacts 328 :=
  ⟨fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ _ => by omega, fun _ _ _ _ _ => by omega,
    fun _ _ => by omega, fun _ _ _ _ => by omega⟩

theorem no_red : ¬ HasMonoClique 328 8 (circ 328 c) true :=
  reduce c modFacts true 7 150 eE invE E.rowB4 E.full
    (hinv_of c true eE invE (by decide +kernel)) (htab_of c true eE E.rowB4 (by decide +kernel))
    (hfull_of E.full (by decide +kernel)) E.noCliqueB

theorem no_blue : ¬ HasMonoClique 328 9 (circ 328 c) false :=
  reduce c modFacts false 8 177 eN invN N.rowR4 N.full
    (hinv_of c false eN invN (by decide +kernel)) (htab_of c false eN N.rowR4 (by decide +kernel))
    (hfull_of N.full (by decide +kernel)) N.noCliqueR

/-- `R(8, 9) ≥ 329`. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 8 9 329 :=
  lowerBound_of_ramsey (circ 328 c) (symm_irr c modFacts (by decide +kernel) (hs_of c (by decide +kernel)))
    no_red no_blue

/-- `R(10, 15) ≥ 1313`, from Theorem 9 with `k = 8, l = 10`. -/
theorem lower_10_15 : LeapsInBounds.Ramsey.LowerBound 10 15 1313 := by
  obtain ⟨G, hr, hs⟩ := xu_xie_exoo_radziszowski_thm9 8 10 328 (by omega) (by omega) lower
  exact ⟨Gᶜ, hs, by simpa using hr⟩

end LeapsInBounds.Proofs.Ramsey89
