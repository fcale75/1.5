import ACSP.HurwitzPairDual

/-!
# The opposite simple module inside the even functions

The only pairing required is the invariant dot product on full
functions against S. Symmetrization then realizes the dual of S
as the submodule vanishing at zero in the other even model.
-/
namespace ACSP.Hurwitz.FixedLine
open Module
noncomputable section
variable {F k G : Type} [Field F] [Fintype F] [DecidableEq F] [Field k] [Group G]

variable {Y : Type} [AddCommGroup Y] [Module k Y] [CharP k 2]
    (τ : G →* (S F k) ≃ₗ[k] (S F k)) (α : G →* Y ≃ₗ[k] Y)

structure Paired where
  val : Y →ₗ[k] Functions F k
  inj : Function.Injective val
  incl : S F k →ₗ[k] Y
  sub : ∀ v, val (incl v) = v.val
  mass : Y
  origin : val mass = delta F k
  Ω : G →* Functions F k ≃ₗ[k] Functions F k
  act : ∀ g y, val (α g y) = Ω g (val y)
  norm : ∀ g u, Ω g (symmetrize F k u) = symmetrize F k (Ω g u)
  dual : ∀ g u, pull τ g (dot (Ω g u)) = dot u

variable (D : Paired τ α) (two : (2 : F) ≠ 0)

def opposite (two : (2 : F) ≠ 0) : Dual k (S F k) →ₗ[k] Y :=
  D.incl.comp ((pairMap two).codRestrict _ (fun l => by
    exact (show (pairMap (k := k) two).range ≤ S F k from (pair_range two).le) (LinearMap.mem_range_self _ l)))

theorem opposite_value (l : Dual k (S F k)) :
    D.val (opposite τ α D two l) = pairMap two l := D.sub _

theorem opposite_dot (u : Functions F k) :
    D.val (opposite τ α D two (dot u)) = symmetrize F k u := by
  rw [opposite_value,pair_dot]

theorem opposite_equivariant : Intertwines τ α (opposite τ α D two) := by
  intro g l
  obtain ⟨v,rfl⟩ := dot_onto l
  obtain ⟨u,rfl⟩ := (D.Ω g).surjective v
  apply D.inj
  rw [D.act,D.dual,opposite_dot,opposite_dot,D.norm]

theorem opposite_injective : Function.Injective (opposite τ α D two) := by
  intro l m eq
  apply pair_injective two
  rw [← opposite_value τ α D,← opposite_value τ α D,eq]

theorem opposite_range : (opposite τ α D two).range = D.incl.range := by
  apply le_antisymm
  · rintro _ ⟨l,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨l,hl⟩ := show v.val ∈ (pairMap two).range by rw [pair_range]; exact v.property
  exact ⟨l,D.inj (by rw [opposite_value,D.sub,hl])⟩

end
end ACSP.Hurwitz.FixedLine
