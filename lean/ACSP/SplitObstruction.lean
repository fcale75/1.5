import ACSP.UnboundedLines
import ACSP.WildAtTwo

/-!
# The split case of the obstruction above two

The comparison input is the coordinate algebra of a finite model
of the actual residual representation. Freeness of this algebra
is not required in the argument.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section

variable {W G k R S Ω Y : Type} [Group W] [Group G] [Field k] [Group Y]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field Ω] [Algebra R Ω]
    [CommRing S] [Algebra R S] [IsDomain S] [IsDiscreteValuationRing S]
    {ε : Quadratic G} {j : W →* G} {I : Subgroup W}
    {τ : W →* (Ω ≃ₐ[R] Ω)} {ρ : G →* GL (Fin 2) k}
    [TopologicalSpace W] [TopologicalSpace G] {N : Subgroup G}
    {loc : Y →* G} {wild : Subgroup Y}

structure IntegralModel (τ : W →* (Ω ≃ₐ[R] Ω)) (j : W →* G)
    (ρ : G →* GL (Fin 2) k) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra R A]
  [finite : Module.Finite R A]
  coordinates : Coordinates A τ ρ j

def HasModel (τ : W →* (Ω ≃ₐ[R] Ω)) (j : W →* G) (ρ : G →* GL (Fin 2) k) : Prop :=
  Nonempty (IntegralModel τ j ρ)

theorem Unbounded.split [CharP k 2] (D : QuadraticData S τ ε j)
    (ct : Continuous j) (normal : I.Normal) (pro : ProTwo I) (V : TameValues τ I) :
    ¬ Unbounded ε N loc wild (HasModel (k := k) τ j) := by
  intro many
  obtain ⟨ρ,⟨F⟩,⟨L⟩⟩ := many 1
  let _ := F.ring
  let _ := F.algebra
  let _ := F.finite
  exact L.sign.split_obstruction L.lc L.det ct normal pro V D F.coordinates

end
end ACSP.TwoLines
