import ACSP.TraceLatticeAction
import ACSP.TateKernelScheme

/-! # The integral comparison, on arbitrary rational representations

Use the covariant Tate module. In the convention where the cyclotomic
character has weight −1, Liu's interval is [−1,0]. The comparison is
for a Z₂-lattice and gives no integral action of a coefficient field. -/
namespace ACSP.TwoLines.LatticeAtTwo
open Module Matrix OddDivision Hecke
open scoped Matrix
noncomputable section
local notation "Z₂" => ℤ_[2]
local notation "Q₂" => ℚ_[2]
open AlgebraicGeometry CategoryTheory MonObj FiniteKernel
variable {R Ω G : Type} [CommRing R] [Field Ω] [Algebra R Ω] [Group G]
    {U : Type} [AddCommGroup U] [Module ℚ_[2] U] [Module ℤ_[2] U]
    {τ : G →* (Ω ≃ₐ[R] Ω)}

/-- The part of the 2-divisible group used here, namely its points,
its Tate module, and the finite kernel of multiplication by two. -/
structure IntegralTate (τ : G →* (Ω ≃ₐ[R] Ω)) (r : G →* Module.End Q₂ U)
    (Λ : Submodule Z₂ U) where
  X : Type
  [add : AddCommGroup X]
  act : G →* (X ≃ₗ[ℤ] X)
  e : Λ ≃+ tateSequences X
  equiv : ∀ g (v w : Λ), w.val = r g v.val → ∀ n, (e w).val n = act g ((e v).val n)
  H : Over (Spec (CommRingCat.of R))
  [grp : GrpObj H]
  [finite : IsFinite H.hom]
  points : (base R Ω ⟶ H) → X
  inj : Function.Injective points
  mul : ∀ x y, points (x*y) = points x + points y
  kernel : ∀ v, (∃ x, points x = v) ↔ v + v = 0
  action : ∀ g x, points (change (τ g).toAlgHom ≫ x) = act g (points x)

attribute [local instance] IntegralTate.add IntegralTate.grp IntegralTate.finite

abbrev CrystallineInterval (G : Type) [Group G] :=
  ∀ {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [FiniteDimensional ℚ_[2] V],
    (G →* Module.End Q₂ V) → ℤ → ℤ → Prop

def CrystallineInterval.duality (C : CrystallineInterval G) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [FiniteDimensional ℚ_[2] V]
    (r : G →* Module.End Q₂ V), C r 0 1 → C (contraAction r) (-1) 0

/-- The essential surjectivity in Liu, Theorem 2.2.1, with signs
converted to the convention in BLGGT. -/
def Liu (τ : G →* (Ω ≃ₐ[R] Ω)) (C : CrystallineInterval G) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [FiniteDimensional ℚ_[2] V]
    [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V] (r : G →* Module.End Q₂ V),
    C r (-1) 0 → ∀ Λ : Submodule Z₂ V, Submodule.IsLattice Q₂ Λ →
      (∀ g x, x ∈ Λ → r g x ∈ Λ) → Nonempty (IntegralTate τ r Λ)

variable {E : Type} [NormedField E] [NormedAlgebra ℚ_[2] E] [IsUltrametricDist E]
  [FiniteDimensional ℚ_[2] E] {C : CrystallineInterval G}

set_option maxHeartbeats 1800000
theorem Liu.columns (liu : Liu τ C) (dual : C.duality)
    (T : G →* GL (Fin 2) (order E)) (h : C (rationalAction (primal T)) 0 1) :
    Nonempty (SchemeLattice τ T) := by
  let : Module Z₂ E := Module.compHom E (algebraMap Z₂ Q₂)
  let : IsScalarTower Z₂ Q₂ E := IsScalarTower.of_compHom _ _ _
  let i : (Fin 2 → order E) ≃+ traceLattice E := traceLatticeEquiv
  have st (g : G) (x) (hx : x ∈ traceLattice E) :
      contraAction (rationalAction (primal T)) g x ∈ traceLattice E := by
    obtain ⟨v,hv⟩ := i.surjective ⟨x,hx⟩
    have hx' : (i v).val = x := congrArg Subtype.val hv
    rw [← hx',show (i v).val = (traceLatticeEquiv v).val from rfl,← traceLattice_action]
    exact Subtype.property _
  obtain ⟨D⟩ := liu _ (dual _ h) _ traceLattice_full st
  exact ⟨{
    X := D.X, act := D.act, e := i.trans D.e,
    equiv := fun g v => D.equiv g (i v) _ (traceLattice_action T g v)
    H := D.H, points := D.points, inj := D.inj, mul := D.mul,
    kernel := D.kernel, action := D.action }⟩

end
end ACSP.TwoLines.LatticeAtTwo
