import ACSP.HurwitzReductionAction

/-!
# From a coefficient model to the corresponding cubic summand

Only the action comparison on the coefficients is supplied.
The twist, its scalar central element and the action on level
characters follow from the reduction map.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

variable {Y : Type} [AddCommGroup Y] [Module k Y] {α : G →* Y ≃ₗ[k] Y}
    {R : Reduction N G} {t : k} {V : Rep.{0} k H}

structure Model (R : Reduction N G) (t : k) (α : G →* Y ≃ₗ[k] Y) (V : Rep.{0} k H) where
  j : Y ≃ₗ[k] V
  act : ∀ g y, V.ρ g (j y) = t^(cubic g).toAdd.val • j (α (R.p g) y)

namespace Model
variable (D : Model R t α V)

def summand : Summand (M := ↥(R.piece t)) α (R.onPiece t) V N where
  p := R.p
  χ g := t^(cubic g).toAdd.val
  i := R.asFunction t
  inj := R.function_injective t
  add m x y := map_add m.val (.ofMul x) (.ofMul y)
  action := R.onPiece_apply t
  j := D.j
  twist := D.act

include D in
omit [N.Normal] in
theorem twist_exists (ne : t ≠ 1) : Nonempty (Twist V N) := by
  obtain ⟨s,gen,one,central⟩ := R.lift_unit
  refine ⟨⟨?_,s,central,t,ne,?_⟩⟩
  · intro n v
    obtain ⟨y,rfl⟩ := D.j.surjective v
    obtain ⟨a,b⟩ := (R.mem n.val).mp n.property
    rw [D.act,a,b,map_one α,show (1 : C₃).toAdd.val = 0 from rfl,pow_zero,one_smul]
    rfl
  intro v
  obtain ⟨y,rfl⟩ := D.j.surjective v
  rw [D.act,gen,one,map_one α,show unit.toAdd.val = 1 from rfl,pow_one]
  rfl

include D in
theorem exclude (no : Subsingleton (LevelCharacters.maps V N)) :
    Excluded (P := ↥(R.piece t)) α (R.onPiece t) :=
  exclude_summand α _ D.summand no

open groupCohomology
variable [FiniteDimensional k V]

include D in
theorem vanishing (ne : t ≠ 1) (zero : finrank k (H1 V) = 0) :
    Excluded (P := ↥(R.piece t)) α (R.onPiece t) := by
  obtain ⟨a⟩ := D.twist_exists ne
  exact D.exclude
    (LevelCharacters.exclude_twisted a.trivial a.z a.central a.t a.ne a.scalar zero)

include D in
theorem unique (ne : t ≠ 1) (one : finrank k (H1 V) = 1) :
    UniqueImage (P := ↥(R.piece t)) α (R.onPiece t) := by
  obtain ⟨a⟩ := D.twist_exists ne
  exact unique_summand α _ D.summand
    ((LevelCharacters.maps_dimension a.trivial a.z a.central a.t a.ne a.scalar).trans one)

end Model

end
end ACSP.Hurwitz.LevelSpace
