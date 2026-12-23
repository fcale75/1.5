import ACSP.SnapperConeMap
import ACSP.SnapperConeSum
import ACSP.SnapperPairMap

/-! # Adjoining a section to the Koszul complex -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {G : Type}

structure Tower (X : Scheme.{0}) (G : Type) where
  row : ℕ → Row X
  s : ∀ _ : G, ∀ n, RowMap (row n) (row (n+1))
  comm : ∀ i j n r, (s i n).f r ≫ (s j (n+1)).f r = (s j n).f r ≫ (s i (n+1)).f r

variable (T : Tower X G)

def Tower.adjoin (i : G) : Tower X G where
  row n := (T.s i n).cone
  s j n := (T.s i n).mapCone (T.s i (n+1)) (T.s j n) (T.s j (n+1)) (T.comm i j n)
  comm j l n r := by
    cases r with
    | zero => exact T.comm j l (n+1) 0
    | succ r =>
      change biprod.map ((T.s j (n+1)).f (r+1)) ((T.s j n).f r) ≫
        biprod.map ((T.s l (n+2)).f (r+1)) ((T.s l (n+1)).f r) =
        biprod.map ((T.s l (n+1)).f (r+1)) ((T.s l n).f r) ≫
        biprod.map ((T.s j (n+2)).f (r+1)) ((T.s j (n+1)).f r)
      rw [pair_map_comp,pair_map_comp,T.comm j l (n+1),T.comm j l n]

def Tower.invertible (i : G) (U : X.Opens) : Prop := ∀ n, (T.s i n).invertible U

theorem Tower.adjoin_invertible (i : G) {j : G} {U : X.Opens} (h : T.invertible j U) :
    (T.adjoin i).invertible j U := by
  rintro n (_|r)
  · exact h (n+1) 0
  exact pair_map_bijective _ _ (h (n+1) (r+1)) (h n r)

def Tower.koszul : List G → Tower X G
  | [] => T
  | i :: l => (Tower.koszul l).adjoin i

theorem Tower.koszul_invertible {i : G} {U : X.Opens} (h : T.invertible i U) (l : List G) :
    (T.koszul l).invertible i U := by
  induction l with
  | nil => exact h
  | cons j l ih => exact (T.koszul l).adjoin_invertible j ih

theorem Tower.koszul_exact {i : G} {U : X.Opens} (h : T.invertible i U)
    {l : List G} (m : i ∈ l) (n : ℕ) : ((T.koszul l).row n).exactOn U := by
  induction l generalizing n with
  | nil => simp at m
  | cons j l ih =>
    apply ((T.koszul l).s j n).cone_exact
    rcases List.mem_cons.mp m with rfl | hi
    · exact Or.inl (T.koszul_invertible h l n)
    exact Or.inr ⟨ih hi n,ih hi (n+1)⟩

end
end ACSP.Polarization.Snapper
