import ACSP.NormalProducts
import ACSP.LocalPair

/-!
# Doubling relative to any nonsingular quaternion subalgebra

Choose z perpendicular to the subalgebra with nonzero norm.
The map (x,y) ↦ x + yz gives the desired coordinates, including
when the quaternion algebra is split.
-/
namespace ACSP.Cayley.Composition
open QuaternionAlgebra
open scoped Quaternion
noncomputable section

variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [Nontrivial O] (C : Composition F O)

namespace Pair
variable {C} (P : C.Pair)
local notation "Q" => ℍ[F,P.a,P.b]
variable [IsScalarTower F O O] [SMulCommClass F O O] {z : O}

def expansion (z : O) : (Q × Q) →ₗ[F] O where
  toFun p := P.map p.1 + P.map p.2 * z
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]
    abel
  map_smul' a x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_mul_assoc,smul_add,RingHom.id_apply]

theorem expansion_injective (ha : P.a ≠ 0) (hb : P.b ≠ 0)
    (hz : z ∈ P.pairing.ker) (nz : C.norm z ≠ 0) :
    Function.Injective (P.expansion z) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  change P.map x + P.map y * z = 0 at h
  have ex : x = 0 := by
    apply P.trace_detects ha hb
    intro w
    rw [← P.re_map,P.product,eq_neg_of_add_eq_zero_left h,neg_mul,P.mixed_right hz,C.pure_iff,
      star_neg,P.pure_product hz]
  rw [ex,map_zero,zero_add] at h
  have e := P.normal_square hz y
  rw [h,zero_mul] at e
  have ey : P.map y = 0 := (smul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr nz)
  have : y = 0 := P.injective ha hb (ey.trans (map_zero P.map).symm)
  rw [ex,this]
  rfl

theorem expansion_mul (hz : z ∈ P.pairing.ker) (x y : Q × Q) :
    P.expansion z x * P.expansion z y =
      P.expansion z (x.1*y.1 + (-C.norm z) • (star y.2 * x.2),y.2*x.1 + x.2*star y.1) := by
  simp only [expansion,LinearMap.coe_mk,AddHom.coe_mk,add_mul,mul_add,
    P.mixed_right hz,P.mixed_left hz,P.normal_product hz,← P.product,map_add,map_smul]
  abel

theorem expansion_star (hz : z ∈ P.pairing.ker) (x : Q × Q) :
    star (P.expansion z x) = P.expansion z (star x.1,-x.2) := by
  simp only [expansion,LinearMap.coe_mk,AddHom.coe_mk,star_add,P.pure_product hz,
    P.conjugation,map_neg,neg_mul]

theorem doubling_at [FiniteDimensional F O] (dim : Module.finrank F O = 8)
    (ha : P.a ≠ 0) (hb : P.b ≠ 0) (hz : z ∈ P.pairing.ker) (nz : C.norm z ≠ 0) :
    ∃ W : Double.Coordinates F Q O, W.incl = P.map ∧ W.c = -C.norm z ∧
      ∀ x y : Q, W.pair.symm (x,y) = P.map x + P.map y * z := by
  have eq : Module.finrank F (Q × Q) = Module.finrank F O := by
    rw [Module.finrank_prod,QuaternionAlgebra.finrank_eq_four,dim]
  have inj := P.expansion_injective ha hb hz nz
  let E := LinearEquiv.ofBijective (P.expansion z)
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩
  let W : Double.Coordinates F Q O :=
    { c := -C.norm z
      pair := E.symm
      mul := by
        intro x y
        apply E.injective
        rw [E.apply_symm_apply]
        conv_lhs =>
          lhs
          rw [← E.apply_symm_apply x]
        conv_lhs =>
          rhs
          rw [← E.apply_symm_apply y]
        exact P.expansion_mul hz _ _
      conj := by
        intro x
        apply E.injective
        rw [E.apply_symm_apply]
        conv_lhs => rw [← E.apply_symm_apply x]
        exact P.expansion_star hz _
      unit := by
        apply E.injective
        rw [E.apply_symm_apply]
        change 1 = P.map 1 + P.map 0 * z
        rw [P.unital,map_zero,zero_mul,add_zero] }
  refine ⟨W,?_,rfl,fun _ _ => rfl⟩
  apply LinearMap.ext
  intro x
  change P.map x + P.map 0 * z = P.map x
  rw [map_zero,zero_mul,add_zero]

theorem doubling [FiniteDimensional F O] (dim : Module.finrank F O = 8)
    (nd : C.Nondegenerate) (ha : P.a ≠ 0) (hb : P.b ≠ 0) :
    ∃ W : Double.Coordinates F Q O, W.incl = P.map ∧ W.c ≠ 0 := by
  obtain ⟨z,hz,nz⟩ := P.exists_normal dim nd ha hb
  obtain ⟨W,h,e,_⟩ := P.doubling_at dim ha hb hz nz
  exact ⟨W,h,e.trans_ne (neg_ne_zero.mpr nz)⟩

end Pair
end
end ACSP.Cayley.Composition
