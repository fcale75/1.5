import ACSP.KernelPointLaw
import ACSP.ThetaBaseChange

/-! # A central extension of the scheme kernel by the multiplicative group

The projection lands in the ambient abelian variety. Its image lies in
the kernel of φ and it admits sections locally on that kernel. -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (φ : X ⟶ Y) [IsMonHom φ]

local notation "S" => Spec (CommRingCat.of k)
local notation "K" => equalizer φ (1 : X ⟶ Y)

structure ThetaScheme where
  T : Over S
  [group : GrpObj T]
  projection : T ⟶ X
  [projection_hom : IsMonHom projection]
  killed : projection ≫ φ = 1
  sections : ∀ x : (K).left, ∃ (U : Over S) (i : U ⟶ K) (s : U ⟶ T),
    IsOpenImmersion i.left ∧ x ∈ Set.range i.left ∧ s ≫ projection = i ≫ equalizer.ι φ 1
  scalar : ∀ (A : Type) [CommRing A] [Algebra k A], Aˣ →* (base k A ⟶ T)
  injective : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Injective (scalar A)
  central : ∀ (A : Type) [CommRing A] [Algebra k A] a x, Commute (scalar A a) x
  exactness : ∀ (A : Type) [CommRing A] [Algebra k A] (x : base k A ⟶ T),
    x ≫ projection = 1 ↔ ∃ a, scalar A a = x
  natural : ∀ {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) a, change f ≫ scalar A a = scalar B (Units.map f.toMonoidHom a)

namespace ThetaScheme
attribute [instance] group projection_hom
variable {φ} (H : ThetaScheme φ)

open KernelCoordinates
variable (A : Type) [CommRing A] [Algebra k A]

def extension : ThetaExtension A (base k A ⟶ H.T) (kernelPoints φ A) where
  scalar := H.scalar A
  inj := H.injective A
  central := H.central A
  q := {
    toFun := fun x => ⟨x ≫ H.projection,by
      change (x ≫ H.projection) ≫ φ = 1
      rw [Category.assoc,H.killed,comp_one]⟩
    map_one' := Subtype.ext (one_comp _)
    map_mul' := fun _ _ => Subtype.ext (mul_comp _ _ _) }
  exactness x := (Subtype.ext_iff).trans (H.exactness A x)

variable {A} {B : Type} [CommRing B] [Algebra k B]

def pull (f : A →ₐ[k] B) : (base k A ⟶ H.T) →* (base k B ⟶ H.T) where
  toFun x := change f ≫ x
  map_one' := comp_one _
  map_mul' _ _ := comp_mul _ _ _

theorem lift_point [IsLocalRing A] (x : kernelPoints φ A) :
    ∃ s, (H.extension A).q s = x := by
  let u := equalizer.lift x.val (show x.val ≫ φ = x.val ≫ (1 : X ⟶ Y) from
    x.property.trans (comp_one _).symm)
  obtain ⟨U,i,s,op,mem,eq⟩ := H.sections (u.left (IsLocalRing.closedPoint A))
  have sub : Set.range u.left ⊆ Set.range i.left := by
    rintro _ ⟨a,rfl⟩
    have sp := IsLocalRing.specializes_closedPoint (R := A) (show PrimeSpectrum A from a)
    exact sp.mem_open (i.left.isOpenEmbedding.isOpen_range.preimage u.left.continuous) mem
  let f : base k A ⟶ U := Over.homMk (IsOpenImmersion.lift i.left u.left sub)
    (by rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,Over.w u])
  have fac : f ≫ i = u := by ext1; exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨f ≫ s,Subtype.ext ?_⟩
  change (f ≫ s) ≫ H.projection = x.val
  rw [Category.assoc,eq,← Category.assoc,fac]
  exact equalizer.lift_ι _ _

end ThetaScheme
end
end ACSP.Inversion
