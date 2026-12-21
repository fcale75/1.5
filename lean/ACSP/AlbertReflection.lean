import ACSP.AlbertOrbit

/-! # The reflection at the first coordinate, over the ground field -/
namespace ACSP.Cayley.Double
open Matrix
noncomputable section

variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {h : Fin 3 → Fˣ} {S : ScalarStar F O}

def signMap (p : space h S) : space h S →ₗ[F] space h S :=
  let a := twiceLeft p - LinearMap.id
  a.comp a + a.comp a - LinearMap.id

theorem signMap_apply (p x : space h S) : signMap p x = signAction p x := rfl

variable (d : Fˣ) (T : ScalarStar F O)
local notation "J" => space (weights d) T
local notation "s" => signMap (origin d T)

theorem sign_entry (x : J) (i j : Fin 3) :
    (s x).val i j = if i = 0 ↔ j = 0 then x.val i j else -x.val i j := by
  rw [signMap_apply,signAction_val]
  simp only [Coordinates.symmetry,Coordinates.peirce,Matrix.add_apply,Matrix.sub_apply,
    Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [origin,Double.first]

theorem sign_involution (x : J) : s (s x) = x := by
  apply Subtype.ext
  ext i j
  rw [sign_entry,sign_entry]
  split <;> simp

theorem reflection_preserves_sq (x : J) : s (sq x) = sq (s x) := by
  apply Subtype.ext
  ext i j
  rw [sign_entry]
  change (if i = 0 ↔ j = 0 then (x.val * x.val) i j else -(x.val * x.val) i j) =
    ((s x).val * (s x).val) i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  by_cases a : i = 0 ↔ j = 0
  · rw [ite_eq_left a]
    apply Finset.sum_congr rfl
    intro k _
    rw [sign_entry,sign_entry]
    split_ifs <;> simp_all
  rw [ite_eq_right a,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [sign_entry,sign_entry]
  split_ifs <;> simp_all
  tauto

def reflection : automorphisms (weights d) T :=
  ⟨{ toLinearMap := s
     invFun := s
     left_inv := sign_involution d T
     right_inv := sign_involution d T },reflection_preserves_sq d T⟩

theorem reflection_axis : IsAxis (reflection d T) :=
  fun x => signAction_val (origin d T) x

end
end ACSP.Cayley.Double
