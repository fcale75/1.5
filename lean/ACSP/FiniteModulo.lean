import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

def FiniteModulo (Z B : Submodule k V) : Prop :=
  ∃ S : Submodule k V, S.FG ∧ Z ≤ S ⊔ B

theorem FiniteModulo.map {Z B : Submodule k V} (h : FiniteModulo Z B) (f : V →ₗ[k] W) :
    FiniteModulo (Z.map f) (B.map f) := by
  obtain ⟨S,fg,le⟩ := h
  exact ⟨_,fg.map f,by rw [← Submodule.map_sup]; exact Submodule.map_mono le⟩

theorem FiniteModulo.mono {Z B Z' B' : Submodule k V} (h : FiniteModulo Z B)
    (left : Z' ≤ Z) (right : B ≤ B') : FiniteModulo Z' B' := by
  obtain ⟨S,fg,le⟩ := h
  exact ⟨_,fg,left.trans (le.trans (sup_le_sup_left right _))⟩

theorem finite_lifts (f : V →ₗ[k] W) (P : Submodule k V) (S : Submodule k W) (fg : S.FG) :
    ∃ T : Submodule k V, T.FG ∧ T ≤ P ∧ S ⊓ P.map f ≤ T.map f := by
  let R := f.domRestrict P
  obtain ⟨g,hg⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  let D := S.comap (LinearMap.range R).subtype
  have fd : D.FG := by
    have : Module.Finite k S := Module.Finite.of_fg fg
    let j : D →ₗ[k] S :=
      (((LinearMap.range R).subtype.comp D.subtype).codRestrict S fun x => x.property)
    have : Module.Finite k D :=
      Module.Finite.of_injective j fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : S => (z : W)) h))
    exact Module.Finite.iff_fg.mp this
  refine ⟨_,fd.map (P.subtype.comp g),?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact (g x).property
  · rintro _ ⟨h,y,hy,rfl⟩
    let b : LinearMap.range R := ⟨f y,⟨⟨y,hy⟩,rfl⟩⟩
    refine ⟨_,⟨b,h,rfl⟩,?_⟩
    exact congrArg Subtype.val (LinearMap.congr_fun hg b)

end
end ACSP.Polarization.Finiteness
