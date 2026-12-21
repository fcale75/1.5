import ACSP.RestrictTranslations

/-! # Points on the complementary summand identified by the projector -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y P Z : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] [GrpObj P] [GrpObj Z]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (V : Multiplicative B ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (e : B →+ B) (j : X ⟶ Z) (r : Z ⟶ X) [IsMonHom r]
    (split : j ≫ r = 𝟙 X)
    (proj : ∀ z : B, V (.ofAdd z) ≫ r ≫ j = V (.ofAdd (z - e z)))

def summandPoints : Multiplicative e.ker →* (pt ⟶ X) :=
  (onPoints r).comp (V.toMonoidHom.comp (AddMonoidHom.toMultiplicative e.ker.subtype))

include proj in
theorem summandPoints_inclusion (x : e.ker) :
    summandPoints V e r (.ofAdd x) ≫ j = V (.ofAdd x.val) := by
  change (V (.ofAdd x.val) ≫ r) ≫ j = _
  rw [Category.assoc,proj,show e x.val = 0 from x.property,sub_zero]

include split proj in
theorem summandPoints_bijective : Function.Bijective (summandPoints V e r) := by
  constructor
  · intro x y h
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    apply Multiplicative.ofAdd.injective
    apply V.injective
    rw [← summandPoints_inclusion V e j r proj x.toAdd,← summandPoints_inclusion V e j r proj y.toAdd]
    exact congrArg (fun a : pt ⟶ X => a ≫ j) h
  · intro a
    obtain ⟨z,hz⟩ := V.surjective (a ≫ j)
    have he := proj z.toAdd
    change V z ≫ r ≫ j = _ at he
    rw [hz,Category.assoc,← Category.assoc j,split,Category.id_comp,← hz] at he
    have mem : z.toAdd ∈ e.ker := by
      have hh : z.toAdd = z.toAdd - e z.toAdd := congrArg Multiplicative.toAdd (V.injective he)
      exact sub_eq_self.mp hh.symm
    refine ⟨.ofAdd ⟨_,mem⟩,?_⟩
    change V z ≫ r = a
    rw [hz,Category.assoc,split,Category.comp_id]

include split proj in
def summandEquiv : Multiplicative e.ker ≃* (pt ⟶ X) :=
  MulEquiv.ofBijective (summandPoints V e r) (summandPoints_bijective V e j r split proj)

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
