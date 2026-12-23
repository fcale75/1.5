import ACSP.DihedralGlobalDimension
import ACSP.SnapperConnecting
import ACSP.CechSheafMap
import ACSP.FiniteModuloInjective

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Inversion.ProjectivePair.Cech FirstPull
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] hasExtForEuler
variable {k : Type} [Field k] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) {M N : X.Modules}
    {S : ShortComplex X.Modules} (e : S.ShortExact)

theorem natural (f : M ⟶ N) (x : Sections p M ⊤) :
    cohomologyMap p 0 f (sectionsEquiv p M x) = sectionsEquiv p N (onSections p f ⊤ x) := by
  let F := (additiveSheaf X).obj M
  let G := (additiveSheaf X).obj N
  let z := ((wholeObject X).eval F).symm x
  let g := (additiveSheaf X).map f
  change (Ext.mk₀ z).comp (Ext.mk₀ g) (add_zero 0) =
    Ext.mk₀ (((wholeObject X).eval G).symm (g.hom.app (.op ⊤) x))
  rw [Ext.mk₀_comp_mk₀]
  apply congrArg Ext.mk₀
  apply ((wholeObject X).eval G).injective
  rw [(wholeObject X).natural,Equiv.apply_symm_apply]
  exact congrArg (fun y : F.obj.obj (.op ⊤) => g.hom.app (.op ⊤) y)
    (((wholeObject X).eval F).apply_symm_apply x)

variable [TopCat.Presheaf.IsFlasque S.X₂.presheaf]

include e in
theorem onto (n : ℕ) : Function.Surjective (Snapper.connecting p e n) := by
  have : TopCat.Sheaf.IsFlasque ((additiveSheaf X).obj S.X₂) := ‹_›
  have v : Subsingleton (sheafGroup p S.X₂ (n+1)) :=
    (wholeObject X).acyclic ((additiveSheaf X).obj S.X₂) n
  intro x
  exact (Snapper.exact_left p e n x).mp (v.elim _ _)

end
end ACSP.Polarization.Finiteness.CoverComplex
