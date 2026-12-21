import ACSP.CechShift
import ACSP.CechHigherComparison

/-! # Shifting on the inverse images of affine intersections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o)

open CategoryTheory.Limits
variable {Y : Scheme.{0}} (f : Y ⟶ X) (S : ShortComplex Y.Modules)
    [Mono S.f] [TopCat.Presheaf.IsFlasque S.X₂.presheaf] [CharP k 2]
local notation "F" => Scheme.Modules.pushforward f

theorem shift_global (ex : S.Exact) (onto : Function.Surjective (S.g.app ⊤)) :
    exactAt p ((F).obj S.X₁) D 0 := by
  let T := S.map (F)
  have : Mono T.f := (F).map_mono S.f
  have : TopCat.Presheaf.IsFlasque T.X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque S.X₂.presheaf f.base
  exact shift_zero p D T (ex.map_of_mono_of_preservesKernel (F) inferInstance inferInstance) onto

variable [IsAffineHom (pullback.diagonal (terminal.from X))] [IsAffineHom f]

theorem shift_affine (ex : S.Exact)
    (onto : ∀ U : Y.Opens, IsAffineOpen U → Function.Surjective (S.g.app U))
    (n : ℕ) (next : exactAt p ((F).obj S.X₃) D n) :
    exactAt p ((F).obj S.X₁) D (n+1) := by
  let T := S.map (F)
  have : Mono T.f := (F).map_mono S.f
  have : TopCat.Presheaf.IsFlasque T.X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque S.X₂.presheaf f.base
  refine shift_succ p D T (ex.map_of_mono_of_preservesKernel (F) inferInstance inferInstance)
    n (fun J => ?_) next
  have : Nonempty J.val := Finset.card_pos.mp (by rw [J.property.2]; omega) |>.to_subtype
  have a : IsAffineOpen (region D J.val) := IsAffineOpen.iInf (fun j : J.val => D.affine j.val)
  exact onto _ (a.preimage f)

end
end ACSP.Inversion.ProjectivePair.Cech
