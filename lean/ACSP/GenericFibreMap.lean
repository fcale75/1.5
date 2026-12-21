import ACSP.GenericFibreCoordinates

/-! # A map of generic fibres gives polynomial expressions on rational points -/
namespace ACSP.Arithmetic.Principal.AffineGroup
open WithConv MvPolynomial
noncomputable section
variable {R I : Type} [CommRing R] [HopfAlgebra ℤ R]
set_option maxHeartbeats 1400000

variable {S : Type} [CommRing S] [HopfAlgebra ℤ S]

structure GenericIso (R S : Type) [CommRing R] [HopfAlgebra ℤ R]
    [CommRing S] [HopfAlgebra ℤ S] where
  pts : ∀ (A : Type) [CommRing A] [Algebra ℚ A], Points R A ≃* Points S A
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (x : Points R A), post f (pts A x) = pts B (post f x)

namespace GenericIso
open ClosedCoordinates
variable (e : GenericIso R S)

def symm : GenericIso S R where
  pts A := (e.pts A).symm
  natural := by
    intro A B _ _ _ _ f x
    apply (e.pts B).injective
    rw [← e.natural,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

theorem regular_pull (a : S) : (fun x => (e.pts ℚ x).ofConv a) ∈ regular R := by
  let y := e.pts (regular R) (evaluation R)
  have eq : (fun x => (e.pts ℚ x).ofConv a) = (y.ofConv a).val := by
    funext x
    have h : post (atPoint (regular R) x) (evaluation R) = x :=
      WithConv.ext (AlgHom.ext fun _ => rfl)
    have f := e.natural (atPoint (regular R) x) (evaluation R)
    rw [h] at f
    exact congrArg (fun z : Points S ℚ => z.ofConv a) f.symm
  rw [eq]
  exact (y.ofConv a).property

variable [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (r : Finset R) (hr : Algebra.adjoin ℤ (r : Set R) = ⊤)
    (s : Finset S) (hs : Algebra.adjoin ℤ (s : Set S) = ⊤)

theorem polynomial : expressedBy (model R r hr).coords ((model S s hs).coords ∘ e.pts ℚ) := by
  apply expressed_of_le
  rw [← AffineGroup.regular_eq]
  apply Algebra.adjoin_le
  rintro _ ⟨a,rfl⟩
  exact e.regular_pull a.val

end GenericIso

end
end ACSP.Arithmetic.Principal.AffineGroup
