import ACSP.HurwitzMinor

/-! # Selected rows for the simple module at 3, twisted by η

The binary dimension is 26. Each pair gives a row number and
its entries, starting with the least significant bit.
-/
namespace ACSP.Hurwitz.Words
open BinaryMinor Module groupCohomology
noncomputable section

def rowsThree : List (ℕ × ℕ) :=
  [(4, 0x514050),
   (5, 0xa280a0),
   (182, 0x92fa274000000),
   (183, 0xe35f398000000),
   (156, 0x2225cba080ea2),
   (157, 0x333a4df0c07f3),
   (158, 0x618195b2c80a0),
   (159, 0xb2c2ead34c0f0),
   (160, 0x1b9c67e755f7b),
   (161, 0x2de4b979aa59d),
   (164, 0x2225f4a288e02),
   (165, 0x333a58f3cc703),
   (172, 0x479dfeb3c4cd8),
   (173, 0x89e657d14846c),
   (1664, 0xa2e65e9f7d1f1),
   (1665, 0xf37ba7e596252),
   (1668, 0x35dcb268bea96),
   (1669, 0x1a64d3bcd7feb),
   (1352, 0x561a6a1c37b7),
   (1353, 0xab2fbf2419d9),
   (1356, 0x706431a64e0bb),
   (1357, 0x90b812fb870dd),
   (1508, 0x8b0b10b2437c9),
   (1509, 0xcd0d20d38194e),
   (1510, 0xe7d75db8de0b7),
   (1511, 0x7969a6dc670d9)]

def pivotsThree : List ℕ :=
  [22, 23, 51, 50, 49, 48, 44, 45, 47, 46, 33, 32, 42, 43,
   25, 24, 37, 36, 41, 40, 39, 38, 35, 34, 27, 26]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem independentThree :
    check 52 pivotsThree (rowsThree.map Prod.snd) = true := by decide +kernel

theorem simpleThree (V : Rep.{0} F H) (b : Basis (Fin 26) F V)
    (entries : matchesRows V b rowsThree)
    (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0) :
    (matrix V b).rank = 26 ∧ finrank F (H1 V) = 0 :=
  vanishing_of_rows V b rowsThree pivotsThree (by decide +kernel) independentThree entries free

end
end ACSP.Hurwitz.Words
