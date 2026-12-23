import ACSP.RemoveTranslationDenominator
import ACSP.GenericFibreAction
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Faithful coordinates on points over rational algebras

No equations for the image or density of the rational points are required.
The two properties of the coordinates are naturality and injectivity. -/
namespace ACSP.Arithmetic.Principal.AffineGroup
open WithConv GenericPoint
noncomputable section
variable {R I : Type} [CommRing R] [HopfAlgebra ℤ R]
set_option maxHeartbeats 2200000

open Coalgebra
theorem regular_stable (R : Type) [CommRing R] [HopfAlgebra ℤ R] : stable (regular R) := by
  let : Module ℤ R := Algebra.toModule
  let v : R → regular R := fun r => ⟨fun x => x.ofConv r,Algebra.subset_adjoin ⟨r,rfl⟩⟩
  apply of_generators (regular R) (S := Set.range (fun r (x : Points R ℚ) => x.ofConv r)) rfl
  rintro _ ⟨r,rfl⟩
  obtain ⟨n,a,c,eq⟩ := TensorProduct.exists_sum_tmul_eq (Bialgebra.comulAlgHom ℤ R r)
  refine ⟨⟨Fin n,inferInstance,v ∘ a,v ∘ c,fun x y => ?_⟩,
    (v (HopfAlgebra.antipodeAlgHom ℤ R r)).property⟩
  refine (AlgHom.convMul_apply x y r).trans ?_
  rw [← Bialgebra.comulAlgHom_apply,eq,map_sum]
  simp [v]

structure FaithfulCoordinates (R I : Type) [CommRing R] [HopfAlgebra ℤ R] where
  coords : ∀ (S : Type) [CommRing S] [Algebra ℚ S], Points R S → I → S
  natural : ∀ {S T : Type} [CommRing S] [CommRing T] [Algebra ℚ S] [Algebra ℚ T]
    (f : S →ₐ[ℚ] T) (x : Points R S) (i : I), f (coords S x i) = coords T (post f x) i
  injective : ∀ (S : Type) [CommRing S] [Algebra ℚ S], Function.Injective (coords S)

namespace FaithfulCoordinates
open ClosedCoordinates
variable (C : FaithfulCoordinates R I)

theorem at_universal (i : I) :
    (C.coords (regular R) (evaluation R) i).val = fun x => C.coords ℚ x i := by
  funext x
  have h : post (atPoint (regular R) x) (evaluation R) = x :=
    WithConv.ext (AlgHom.ext fun _ => rfl)
  have t := C.natural (atPoint (regular R) x) (evaluation R) i
  rw [h] at t
  exact t

theorem sub : coordinateAlgebra (C.coords ℚ) ≤ regular R := by
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  change (fun x => C.coords ℚ x i) ∈ regular R
  rw [← C.at_universal i]
  exact Subtype.property _


theorem epi :
    determined (Subalgebra.inclusion C.sub).toRingHom := by
  intro S _ u v agree
  let : Algebra ℚ S := (u.comp (algebraMap ℚ (regular R))).toAlgebra
  let f : regular R →ₐ[ℚ] S := { u with commutes' := fun _ => rfl }
  let g : regular R →ₐ[ℚ] S :=
    { v with commutes' := fun q => (agree (algebraMap ℚ (coordinateAlgebra (C.coords ℚ)) q)).symm }
  have eq : post f (evaluation R) = post g (evaluation R) := by
    apply C.injective S
    funext i
    rw [← C.natural,← C.natural]
    let a : coordinateAlgebra (C.coords ℚ) :=
      ⟨fun x => C.coords ℚ x i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
    have e : C.coords (regular R) (evaluation R) i = Subalgebra.inclusion C.sub a :=
      Subtype.ext (C.at_universal i)
    rw [e]
    exact agree a
  have eq' : f = g := by
    apply AlgHom.ext_of_eq_adjoin (s := Set.range (fun r (x : Points R ℚ) => x.ofConv r)) rfl
    rintro _ ⟨r,rfl⟩
    exact congrArg (fun z => z.ofConv r) eq
  exact congrArg AlgHom.toRingHom eq'

theorem generate (h : stable (coordinateAlgebra (C.coords ℚ))) :
    regular R = coordinateAlgebra (C.coords ℚ) :=
  GenericPoint.equal _ _ h (regular_stable R) C.sub C.epi

end FaithfulCoordinates
end
end ACSP.Arithmetic.Principal.AffineGroup
