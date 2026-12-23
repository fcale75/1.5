import ACSP.HurwitzFiveRepresentatives

/-!
# Descent to the coefficient field of the matrices

Given a basis over k, take its span over L. If the two generators
preserve this span then their restrictions are injective and
hence surjective. Thus every word acts on the span.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module Words Presentation groupCohomology
noncomputable section
variable {k : Type} [Field k] (V : Rep.{0} k H)

open Machine BaseField
variable {L : Type} [Field L] [Algebra L k] [Module L V] [IsScalarTower L k V]
    {n : ℕ} (c : Basis (Fin n) k V)

abbrev formSpace (L : Type) [Field L] [Module L V] := Submodule.span L (Set.range c)

def Preserves (L : Type) [Field L] [Module L V] (g : H) : Prop :=
  ∀ x ∈ formSpace V c L, V.ρ g x ∈ formSpace V c L

theorem preserve_of_columns (g : H) (h : ∀ i, V.ρ g (c i) ∈ formSpace V c L) :
    Preserves V c L g := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h i
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul a x _ hx =>
    rw [← IsScalarTower.algebraMap_smul k a x,map_smul,IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ a hx

theorem preserve_inv (g : H) (h : Preserves V c L g) : Preserves V c L g⁻¹ := by
  let U := formSpace V c L
  have : FiniteDimensional L U := Module.Finite.of_basis (c.restrictScalars L)
  let f : U →ₗ[L] U := ((V.ρ g).restrictScalars L).restrict h
  have inv (x : V) : V.ρ g⁻¹ (V.ρ g x) = x := by
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  have inj : Function.Injective f := by
    intro x y e
    have t : V.ρ g x.val = V.ρ g y.val := congrArg (fun u : U => u.val) e
    exact Subtype.ext (by rw [← inv x.val,t,inv])
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj ⟨x,hx⟩
  have eq : V.ρ g y.val = x := congrArg (fun u : U => u.val) hy
  rw [← eq,inv]
  exact y.property

variable (gens : ∀ g : Gen, ∀ i, V.ρ (PresentedGroup.of g) (c i) ∈ formSpace V c L)

include gens in
theorem preserve_word (g : H) : Preserves V c L g := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective rels g
  induction w using FreeGroup.induction_on with
  | one =>
    intro x hx
    rwa [map_one,map_one,Module.End.one_apply]
  | of i => exact preserve_of_columns V c _ (gens i)
  | inv_of i ih =>
    rw [map_inv]
    exact preserve_inv V c _ ih
  | mul x y hx hy =>
    intro v hv
    rw [map_mul,map_mul,Module.End.mul_apply]
    exact hx _ (hy v hv)

def onSpan : Representation L H (formSpace V c L) where
  toFun g := ((V.ρ g).restrictScalars L).restrict (preserve_word V c gens g)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change V.ρ 1 v.val = v.val
    rw [map_one,Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change V.ρ (g*h) v.val = V.ρ g (V.ρ h v.val)
    rw [map_mul,Module.End.mul_apply]


end
end ACSP.Hurwitz.FiniteModel
