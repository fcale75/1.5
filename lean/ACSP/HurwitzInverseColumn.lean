import ACSP.HurwitzPairLabels

/-!
# The inverse column from the forward comparison

The verified inverse of each binary matrix sends the encoding
of the mass at zero to the corresponding inverse Weil image.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words Presentation Machine
local notation "K" => ZMod 5
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient K G) (D : Formulas K k) {t : k} (root : t^2+t+1 = 0)

variable (a : k) (x : ℕ → Space K)

theorem projected_first :
    projectEven (bitsFive a x 0) = point K k := by
  rw [bits_zero]
  apply Subtype.ext
  change Lift.down ((S K k).mkQ 0,(1:k)) = delta K k
  rw [Lift.down_apply,map_zero,one_smul,zero_add]

omit [N.Normal] in
theorem inverse_column (cols : ProjectedColumns R C D root (bitsFive a x)) (g : Gen) :
    smallRead (bitsFive a x) (inverseMass g) =
      (evenTwist R C D root).ρ (PresentedGroup.of g)⁻¹ (point K k) := by
  let V := evenTwist R C D root
  let b : ℕ → V := fun i => projectEven (bitsFive a x i)
  have col (u : Bool) (i : ℕ) (hi : i < count 5) :
      V.ρ (if u then B else A) (b i) = Formula.decode 5 b (Formula.column 5 u i) := by
    cases u
    · exact cols false i hi
    exact cols true i hi
  have act := of_columns V _ _ _ (Formula.columns 5 b (.inr rfl) col) five_checks
  have one : Formula.decode 5 b 1 = point K k :=
    (Formula.decode_single 5 b 0 (by decide)).trans (projected_first a x)
  rw [decode_small R C D root]
  change Formula.decode 5 b (inverseMass g) = V.ρ _ (point K k)
  rw [← one]
  cases g
  · exact act.ai 1
  exact act.bi 1

omit [N.Normal] in
theorem inverse_site (h : Labels x) (cols : ProjectedColumns R C D root (bitsFive a x))
    (g : Gen) (j : ℕ) (hj : j < 63) :
    inverseValue R C D root (PresentedGroup.of g) (x j) =
      readFour a (chunk (inverseMass g) j) := by
  let l : Y K k →ₗ[k] k := (LinearMap.proj (x j)).comp (Y K k).subtype
  have e := congrArg l (inverse_column R C D root a x cols g).symm
  have r := read_site a (fun i => projectEven (bitsFive a x i)) l 252 j
    (by omega) (projected_site a x h j hj) (inverseMass g)
  unfold smallRead at e
  refine e.trans (Eq.trans ?_ r)
  apply congrArg l
  apply Finset.sum_congr rfl
  intro i _
  rfl

end
end ACSP.Hurwitz.FiniteModel
