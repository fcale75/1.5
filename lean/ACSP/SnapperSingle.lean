import ACSP.SnapperDifference
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

variable {G : Type}

open scoped ZeroObject

def single (M : X.Modules) : Row X where
  M
    | 1 => M
    | _ => 0
  d _ := 0
  zero := isZero_zero _
  comp _ := zero_comp

def single_map (a : M ⟶ N) : RowMap (single M) (single N) where
  f
    | 1 => a
    | _ => 0
  comm _ := (comp_zero).trans (zero_comp).symm

theorem single_finite {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {d : ℕ}
    (h : bounded p d M) : (single M).finite p d 1 := by
  constructor
  · rintro (_|(_|i))
    · exact bounded_zero (isZero_zero _)
    · exact h
    exact bounded_zero (isZero_zero _)
  rintro (_|(_|i)) hi
  · omega
  · omega
  exact isZero_zero _

theorem zero_bijective (U : X.Opens) (a : M ⟶ N) (h : IsZero M) (j : IsZero N) :
    Function.Bijective (a.app U) := by
  exact ⟨fun x y _ => (zero_section h x).trans (zero_section h y).symm,
    fun z => ⟨0,(zero_section j _).trans (zero_section j z).symm⟩⟩

theorem single_invertible {a : M ⟶ N} {U : X.Opens} (h : Function.Bijective (a.app U)) :
    (single_map a).invertible U := by
  rintro (_|(_|i))
  · exact zero_bijective _ _ (isZero_zero _) (isZero_zero _)
  · exact h
  exact zero_bijective _ _ (isZero_zero _) (isZero_zero _)

variable (F : ℕ → X.Modules) (s : G → ∀ n, F n ⟶ F (n+1))
    (sq : ∀ i j n, s i n ≫ s j (n+1) = s j n ≫ s i (n+1))

def single_tower (sq : ∀ i j n, s i n ≫ s j (n+1) = s j n ≫ s i (n+1)) : Tower X G where
  row n := single (F n)
  s i n := single_map (s i n)
  comm i j n r := by
    match r with
    | 0 => rfl
    | 1 => exact sq i j n
    | _+2 => rfl

include sq in
theorem difference_of_sections {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (d : ℕ)
    (b : ∀ n, bounded p d (F n)) (l : List G)
    (cov : ∀ x : X, ∃ i ∈ l, ∃ V : X.Opens, x ∈ V ∧
      ∀ W ≤ V, ∀ n, Function.Bijective ((s i n).app W)) :
    (fwdDiff (1:ℕ))^[l.length] (fun n => coherentEuler p d (F n)) = 0 := by
  let T := single_tower F s sq
  have eq (n : ℕ) : (T.row n).total p d 1 = coherentEuler p d (F n) := by
    rw [Row.total.eq_2,Row.total,sub_zero]
    rfl
  rw [← funext eq]
  refine T.difference_zero (fun n => single_finite (b n)) l ?_
  intro x
  obtain ⟨i,hi,V,hx,h⟩ := cov x
  exact ⟨i,hi,V,hx,fun W hw n => single_invertible (h W hw n)⟩

end
end ACSP.Polarization.Snapper
