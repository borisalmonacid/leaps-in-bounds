import LeapsInBounds.Proofs.RamseyCirc
import LeapsInBounds.Proofs.Ramsey513
import LeapsInBounds.Proofs.Ramsey88.E.Chain
import LeapsInBounds.Proofs.Ramsey88.N.Chain

/-!
# LeapsInBounds.Proofs.Ramsey88 — `R(8, 8) ≥ 282` and Consequences

Proves `LeapsInBounds.Ramsey.LowerBound 8 8 282` for the graph of `ramsey-8-8-lower-282.g6`,
the Paley graph of order 281: vertices `u, v` of `Z_281` are adjacent when `conn` has bit `(v - u) mod 281`.
By `RamseyCirc.reduce` it is enough that the 140 neighbors of `0` have no `K_7` and the
140 non-neighbors of `0` have no independent set of size 7; both are kernel searches
with the greedy-coloring checker `checkAuto4` of `Ramsey513.Core` (`Ramsey88.E`, `Ramsey88.N`).
-/

namespace LeapsInBounds.Proofs.Ramsey88

open LeapsInBounds.Proofs.RamseyCirc
open LeapsInBounds.Proofs.Ramsey513
open LeapsInBounds.Proofs.RamseyTwin

/-- The connection set, as a bit mask. -/
def conn : Nat := 0x1b78ba137e65193ceba0f1880b096ad7a23b7117ad5a4340463c175cf26299fb21747b6

def c (d : Nat) : Bool := conn.testBit d

/-- The neighbors of `0`, in increasing order. -/
def listE : List Nat := [1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 17, 18, 20, 25, 28, 29, 31, 32, 33, 34, 35, 36, 39, 40, 43, 45, 49, 50, 53, 56, 57, 58, 59, 62, 63, 64, 66, 68, 69, 70, 72, 78, 79, 80, 81, 85, 86, 90, 98, 100, 101, 106, 109, 111, 112, 114, 116, 118, 119, 121, 123, 124, 125, 126, 128, 132, 136, 137, 138, 140, 141, 143, 144, 145, 149, 153, 155, 156, 157, 158, 160, 162, 163, 165, 167, 169, 170, 172, 175, 180, 181, 183, 191, 195, 196, 200, 201, 202, 203, 209, 211, 212, 213, 215, 217, 218, 219, 222, 223, 224, 225, 228, 231, 232, 236, 238, 241, 242, 245, 246, 247, 248, 249, 250, 252, 253, 256, 261, 263, 264, 265, 267, 271, 272, 273, 274, 276, 277, 279, 280]

/-- The non-neighbors of `0` other than `0`, in increasing order. -/
def listN : List Nat := [3, 6, 11, 12, 13, 15, 19, 21, 22, 23, 24, 26, 27, 30, 37, 38, 41, 42, 44, 46, 47, 48, 51, 52, 54, 55, 60, 61, 65, 67, 71, 73, 74, 75, 76, 77, 82, 83, 84, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 102, 103, 104, 105, 107, 108, 110, 113, 115, 117, 120, 122, 127, 129, 130, 131, 133, 134, 135, 139, 142, 146, 147, 148, 150, 151, 152, 154, 159, 161, 164, 166, 168, 171, 173, 174, 176, 177, 178, 179, 182, 184, 185, 186, 187, 188, 189, 190, 192, 193, 194, 197, 198, 199, 204, 205, 206, 207, 208, 210, 214, 216, 220, 221, 226, 227, 229, 230, 233, 234, 235, 237, 239, 240, 243, 244, 251, 254, 255, 257, 258, 259, 260, 262, 266, 268, 269, 270, 275, 278]

def eE (i : Nat) : Nat := listE.getD i 0
def invE (d : Nat) : Nat := listE.idxOf d
def eN (i : Nat) : Nat := listN.getD i 0
def invN (d : Nat) : Nat := listN.idxOf d

theorem modFacts : ModFacts 281 :=
  ⟨fun _ _ _ _ _ _ => by omega, fun _ _ _ _ _ _ _ => by omega, fun _ _ _ _ _ => by omega,
    fun _ _ => by omega, fun _ _ _ _ => by omega⟩

theorem no_red : ¬ HasMonoClique 281 8 (circ 281 c) true :=
  reduce c modFacts true 7 140 eE invE E.rowB4 E.full
    (hinv_of c true eE invE (by decide +kernel)) (htab_of c true eE E.rowB4 (by decide +kernel))
    (hfull_of E.full (by decide +kernel)) E.noCliqueB

theorem no_blue : ¬ HasMonoClique 281 8 (circ 281 c) false :=
  reduce c modFacts false 7 140 eN invN N.rowR4 N.full
    (hinv_of c false eN invN (by decide +kernel)) (htab_of c false eN N.rowR4 (by decide +kernel))
    (hfull_of N.full (by decide +kernel)) N.noCliqueR

/-- `R(8, 8) ≥ 282`. -/
theorem lower : LeapsInBounds.Ramsey.LowerBound 8 8 282 :=
  lowerBound_of_ramsey (circ 281 c) (symm_irr c modFacts (by decide +kernel) (hs_of c (by decide +kernel)))
    no_red no_blue

/-- `R(9, 15) ≥ 1125`, from Theorem 9 with `k = 8, l = 9`. -/
theorem lower_9_15 : LeapsInBounds.Ramsey.LowerBound 9 15 1125 := by
  obtain ⟨G, hr, hs⟩ := xu_xie_exoo_radziszowski_thm9 8 9 281 (by omega) (by omega) lower
  exact ⟨Gᶜ, hs, by simpa using hr⟩

end LeapsInBounds.Proofs.Ramsey88
