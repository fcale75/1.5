import ACSP.AffineGroupConclusion

/-! # Closed affine coordinates on the generic fibre

For a natural system of coordinates cut out by equations over ℚ,
the coordinate functions on rational points generate precisely the
restrictions of the regular functions. No density hypothesis is needed. -/
namespace ACSP.Arithmetic.Principal.AffineGroup
open WithConv MvPolynomial
noncomputable section
variable {R I : Type} [CommRing R] [HopfAlgebra ℤ R]
set_option maxHeartbeats 1400000

def post {S T : Type} [CommRing S] [CommRing T] [Algebra ℚ S] [Algebra ℚ T]
    (f : S →ₐ[ℚ] T) (x : Points R S) : Points R T :=
  toConv ((f.restrictScalars ℤ).comp x.ofConv)

structure ClosedCoordinates (R I : Type) [CommRing R] [HopfAlgebra ℤ R] where
  coords : ∀ (S : Type) [CommRing S] [Algebra ℚ S], Points R S → I → S
  natural : ∀ {S T : Type} [CommRing S] [CommRing T] [Algebra ℚ S] [Algebra ℚ T]
    (f : S →ₐ[ℚ] T) (x : Points R S) (i : I), f (coords S x i) = coords T (post f x) i
  injective : Function.Injective (coords ℚ)
  equations : Set (MvPolynomial I ℚ)
  image : ∀ (S : Type) [CommRing S] [Algebra ℚ S] (x : I → S),
    x ∈ Set.range (coords S) ↔ ∀ f ∈ equations, aeval x f = 0

namespace ClosedCoordinates
variable (C : ClosedCoordinates R I)

def atPoint (A : Subalgebra ℚ (Points R ℚ → ℚ)) (x : Points R ℚ) : A →ₐ[ℚ] ℚ :=
  (Pi.evalAlgHom ℚ (fun _ : Points R ℚ => ℚ) x).comp A.val

def evaluation (R : Type) [CommRing R] [HopfAlgebra ℤ R] : Points R (regular R) :=
  toConv ({
    toFun := fun r => ⟨fun x : Points R ℚ => x.ofConv r,show (fun x : Points R ℚ => x.ofConv r) ∈ regular R from Algebra.subset_adjoin ⟨r,rfl⟩⟩
    map_one' := Subtype.ext (funext fun x : Points R ℚ => map_one x.ofConv)
    map_zero' := Subtype.ext (funext fun x : Points R ℚ => map_zero x.ofConv)
    map_add' := fun a b => Subtype.ext (funext fun x : Points R ℚ => map_add x.ofConv a b)
    map_mul' := fun a b => Subtype.ext (funext fun x : Points R ℚ => map_mul x.ofConv a b)
    commutes' := fun z => Subtype.ext (funext fun x : Points R ℚ => x.ofConv.commutes z)
    } : R →ₐ[ℤ] regular R)

theorem coords_regular : coordinateAlgebra (C.coords ℚ) ≤ regular R := by
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  let z := C.coords (regular R) (evaluation R) i
  have e : (fun x => C.coords ℚ x i) = z.val := by
    funext x
    have h : post (atPoint (regular R) x) (evaluation R) = x :=
      WithConv.ext (AlgHom.ext fun _ => rfl)
    have t := C.natural (atPoint (regular R) x) (evaluation R) i
    rw [h] at t
    exact t.symm
  change (fun x => C.coords ℚ x i) ∈ regular R
  rw [e]
  exact z.property

theorem regular_coords : regular R ≤ coordinateAlgebra (C.coords ℚ) := by
  let A := coordinateAlgebra (C.coords ℚ)
  let t : I → A := fun i => ⟨fun x => C.coords ℚ x i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  have ht : t ∈ Set.range (C.coords A) := by
    apply (C.image A t).mpr
    intro p hp
    apply Subtype.ext
    funext x
    change ((atPoint A x).comp (aeval t)) p = 0
    rw [comp_aeval]
    exact (C.image ℚ (C.coords ℚ x)).mp ⟨x,rfl⟩ p hp
  obtain ⟨y,hy⟩ := ht
  have eval_y (x : Points R ℚ) : post (atPoint A x) y = x := by
    apply C.injective
    funext i
    rw [← C.natural,hy]
    rfl
  apply Algebra.adjoin_le
  rintro _ ⟨a,rfl⟩
  have eq : (fun x : Points R ℚ => x.ofConv a) = (y.ofConv a).val := by
    funext x
    exact congrArg (fun z : Points R ℚ => z.ofConv a) (eval_y x).symm
  change (fun x : Points R ℚ => x.ofConv a) ∈ A
  rw [eq]
  exact (y.ofConv a).property

theorem regular_eq : regular R = coordinateAlgebra (C.coords ℚ) :=
  le_antisymm C.regular_coords C.coords_regular

end ClosedCoordinates

end
end ACSP.Arithmetic.Principal.AffineGroup
