import ACSP.HerbrandOrbits

/-! # A trivial integral summand contributes the degree -/
namespace ACSP.Herbrand
noncomputable section
open Subgroup
variable {A B : Type} [CommGroup A] [CommGroup B]
local notation "Z" => Multiplicative ℤ

theorem prod_index (H K : Subgroup A) (J L : Subgroup B) :
    (H.prod J).relIndex (K.prod L) = H.relIndex K * J.relIndex L := by
  let e := (Subgroup.prodEquiv K L).symm
  rw [Subgroup.relIndex,← Subgroup.index_comap_of_surjective _ (f := e.toMonoidHom) e.surjective]
  exact Subgroup.index_prod (H.subgroupOf K) (J.subgroupOf L)

theorem trivial_zero (N D : A →* A) (m : ℕ) :
    order (N.prodMap (powMonoidHom m : Z →* Z)) (D.prodMap (1 : Z →* Z)) =
      order N D * m := by
  have eq : (1 : Z →* Z).ker = ⊤ := top_unique (fun _ _ => rfl)
  rw [order,MonoidHom.range_prodMap,MonoidHom.ker_prodMap,prod_index,eq,
    Subgroup.relIndex_top_right,powers_index]
  rfl

theorem trivial_one (N D : A →* A) {m : ℕ} (ne : m ≠ 0) :
    order (D.prodMap (1 : Z →* Z)) (N.prodMap (powMonoidHom m : Z →* Z)) =
      order D N := by
  have eq : (powMonoidHom m : Z →* Z).ker = ⊥ :=
    MonoidHom.ker_eq_bot _ (pow_left_injective ne)
  rw [order,MonoidHom.range_prodMap,MonoidHom.ker_prodMap,prod_index,eq,
    Subgroup.relIndex_bot_right,mul_one]
  rfl

end
end ACSP.Herbrand
