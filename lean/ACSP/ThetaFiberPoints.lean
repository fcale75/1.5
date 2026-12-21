import ACSP.ThetaLift
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Unramified.Field
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A reduced finite algebra is detected on its geometric points -/
namespace ACSP.Inversion
open Module IsLocalRing
noncomputable section
variable {k R S : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] [CommRing S] [Algebra k S] [FiniteDimensional k S]


theorem reduced_rank [IsReduced S] [Finite (S →ₐ[k] k)] :
    finrank k S ≤ Nat.card (S →ₐ[k] k) := by
  have := IsArtinianRing.of_finite k S
  let ev : S →ₗ[k] ((S →ₐ[k] k) → k) := LinearMap.pi (fun p : S →ₐ[k] k => p.toLinearMap)
  have inj : Function.Injective ev := by
    intro x y eq
    apply (IsArtinianRing.equivPi S).injective
    funext m
    rw [IsArtinianRing.equivPi_apply, IsArtinianRing.equivPi_apply, Ideal.Quotient.eq]
    obtain ⟨p,hp⟩ := maximal_of_point k m.asIdeal m.isMaximal
    rw [← hp,map_sub,sub_eq_zero]
    exact congrFun eq p
  let := Fintype.ofFinite (S →ₐ[k] k)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Nat.card_eq_fintype_card]
  rwa [finrank_pi] at bound

end
end ACSP.Inversion
