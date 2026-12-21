import ACSP.SurfacePoints
import ACSP.ComponentComparison

/-!
# Equality of the two arithmetic groups on the component

The level on the special unitary group is the inverse image of the
level on the similitudes. Surjectivity of the resulting map of lattices
uses the arithmetic of the multiplier and determinant. The isomorphism
is given on the nose by the column matrices in the chosen basis.
-/
namespace ACSP.Picard.Sim
open Matrix Shear Hermitian NumberField Module Arithmetic
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
    {I : Type} {t q : ℕ} [Fact t.Prime]
    {D V A : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    [Group A] [TopologicalSpace A]

local notation "E" => QuadraticAlgebra F a 0

theorem ComponentGroup.lattices
    {G : Mat E} {L : Subgroup (Pairs E)} {σ : I → E →+* ℚ_[t]} {C : I → GL (Fin 3) ℚ_[t]}
    (S : ComponentGroup G L q σ C) (i : I) (ha : ∀ τ : F →+* ℝ, τ a < 0)
    (nd : G.det ≠ 0)
    (H : Form D V) (ι : E →+* D) (b : Basis (Fin 3) D V)
    (st : ∀ x, star (ι x) = ι (star x)) (gram : ∀ i j, H.h (b i) (b j) = ι (G i j))
    (d : H.special ι b →* A) (U : OpenSubgroup A)
    (level : ∀ y, rationalInclusion H ι b y ∈ L ↔ d y ∈ U) :
    ∃ e : lattice d U ≃* L, ∀ y, (e y).val = rationalInclusion H ι b y.val := by
  let f := rationalInclusion H ι b
  let j := (f.comp (lattice d U).subtype).codRestrict L (fun y => (level _).mpr y.property)
  have inj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (rational_injective H ι b (congrArg Subtype.val h))
  have surj : Function.Surjective j := by
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := (rational_range H ι b st gram x).mpr (S.special i ha nd hx)
    exact ⟨⟨y,(level y).mp hx⟩,rfl⟩
  exact ⟨MulEquiv.ofBijective j ⟨inj,surj⟩,fun y => rfl⟩

end
end ACSP.Picard.Sim
