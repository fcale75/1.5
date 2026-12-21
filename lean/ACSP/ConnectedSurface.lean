import ACSP.SurfaceLevel
import ACSP.FullSurfaceLevel
import ACSP.SurfaceLattice

/-!
# Restriction to the component of the base point

Separate the first cohomology of the base component from that of
the remaining components at this one level. Its arithmetic group
is initially the lattice of rational similitudes. The comparison
with the special unitary lattice is functorial in degree one.
-/
namespace ACSP.Picard.Sim
open Arithmetic
noncomputable section

variable {R B A I k V Y : Type} [Group R] [Group B] [Group A] [TopologicalSpace A]
    [Field k] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    {d : R →* A} {f : R →* B} {W : OpenSubgroup A} {L : Subgroup B}
    {t q : ℕ} [Fact t.Prime] {ι : J t I q →* A} {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}

abbrev first (L : Subgroup B) (k : Type) [Field k] :=
  ↥(groupCohomology.H1 (Rep.trivial k L k))

def value (L : Subgroup B) (k : Type) [Field k] :
    first L k ≃ₗ[k] (Additive L →+ k) :=
  (groupCohomology.H1IsoOfIsTrivial (Rep.trivial k L k)).toLinearEquiv

def cohomologyIso (k : Type) [Field k] (e : lattice d W ≃* L) :
    first L k ≃ₗ[k] degreeOne d W k := by
  let a : (Additive L →+ k) ≃ₗ[k] (Additive (lattice d W) →+ k) := {
    toFun := fun h => h.comp e.toMonoidHom.toAdditive
    invFun := fun h => h.comp e.symm.toMonoidHom.toAdditive
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    left_inv := fun h => AddMonoidHom.ext fun x =>
      congrArg (fun z => h (.ofMul z)) (e.apply_symm_apply x.toMul)
    right_inv := fun h => AddMonoidHom.ext fun x =>
      congrArg (fun z => h (.ofMul z)) (e.symm_apply_apply x.toMul) }
  exact ((value L k).trans a).trans (evaluateClass d W k).symm

structure Comparison (d : R →* A) (W : OpenSubgroup A) (f : R →* B)
    (L : Subgroup B) (ι : J t I q →* A) (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
    (Y : Type) [AddCommGroup Y] [Module k Y] where
  parts : fullFixed q ρ ≃ₗ[k] first L k × Y
  action : ∀ h (v : fullFixed q ρ) (γ : R), (ι h)⁻¹ * d γ ∈ W →
    ∀ x y : L, y.val = (f γ)⁻¹ * x.val * f γ →
      value L k (parts v).1 (.ofMul y) = value L k (parts ⟨act q ρ h v.val,full_stable q ρ h _ v.property⟩).1 (.ofMul x)

theorem Comparison.component [Finite I] (S : Comparison d W f L ι ρ Y)
    (tk : (t:k) ≠ 0) (e : lattice d W ≃* L)
    (he : ∀ x, (e x).val = f x.val) : Nonempty (Component d W ι ρ) := by
  obtain ⟨r,sec,actr⟩ := multiplier_projection q ρ tk
  refine ⟨{
    read := (cohomologyIso k e).toLinearMap.comp ((LinearMap.fst k (first L k) Y).comp
      (S.parts.toLinearMap.comp r))
    onto := ?_
    rational := ?_
  }⟩
  · intro c
    refine ⟨(S.parts.symm ((cohomologyIso k e).symm c,0)).val,?_⟩
    change cohomologyIso k e (S.parts (r _)).1 = c
    rw [sec,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  intro h v γ hγ x y eq
  have conj : (e y).val = (f γ)⁻¹ * (e x).val * f γ := by
    rw [he,he,eq,map_mul,map_mul,map_inv]
  have compat : r (act q ρ h v) =
      ⟨act q ρ h (r v).val,full_stable q ρ h _ (r v).property⟩ := Subtype.ext (actr h v)
  change evaluateClass d W k (cohomologyIso k e (S.parts (r v)).1) (.ofMul y) =
    evaluateClass d W k (cohomologyIso k e (S.parts (r (act q ρ h v))).1) (.ofMul x)
  rw [compat]
  simp only [cohomologyIso,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact S.action h (r v) γ hγ (e x) (e y) conj

end
end ACSP.Picard.Sim
