import ACSP.HilbertDoubleClass
import ACSP.HilbertPlaceTest
import ACSP.TorusRelation

/-! # Testing a double class on one symplectic plane -/
namespace ACSP.Kernel
noncomputable section
open Filter Relations CircleExtension
variable {ι R : Type} [Group R] {L : LocalGroups ι}

theorem LocalDouble.detected_of_map (D : LocalDouble L) (v : ι)
    (f : R →* L.G v) (w : relations R) (h : wordSign (D.c v) f w.val.val ≠ 0) :
    D.detected := by
  let F := FreeGroup.lift (fun r => FreeGroup.of (f r))
  have eq : (value (L.G v)).comp F = f.comp (value R) := by
    apply FreeGroup.ext_hom
    intro x
    simp only [F,MonoidHom.comp_apply,FreeGroup.lift_apply_of,value_on]
  have sub : (derived R).map F ≤ derived (L.G v) := by
    rw [derived,commutator_def,Subgroup.map_commutator,derived,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  have mem : F w.val.val ∈ derived (L.G v) := sub ⟨_,w.val.property,rfl⟩
  have one : value (L.G v) (F w.val.val) = 1 := by
    refine (DFunLike.congr_fun eq w.val.val).trans ?_
    rw [MonoidHom.comp_apply,show value R w.val.val = 1 from w.property,map_one]
  let _ : MeasurableSpace (L.G v) := borel (L.G v)
  have lift : (wordLift (D.c v) (MonoidHom.id _)).comp F = wordLift (D.c v) f := by
    apply FreeGroup.ext_hom
    intro x
    simp only [F,MonoidHom.comp_apply,wordLift,FreeGroup.lift_apply_of,MonoidHom.id_apply]
  refine ⟨v,⟨⟨_,mem⟩,one⟩,fun z => h ?_⟩
  exact (congrArg CircleExtension.coord (DFunLike.congr_fun lift w.val.val)).symm.trans z

open Hecke QuadraticForms NumberField IsDedekindDomain Sp SquareClasses FiniteIdeles LocalGroups TwoLines
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable (D : LocalDouble M)

/-- Only the torus formula on a single plane at a single place is needed.
The parameters may be restricted to totally positive elements of F. -/
def LocalDouble.planeSymbol (v : Pl) (f : GroupSp (Fin 1) (Kᵥ v) →* M.G v) : Prop :=
  ∀ d ∈ positiveElements F, ∀ a ∈ positiveElements F,
    parity (wordSign (D.c v) f (RankOne.relation (0 : Fin 1)
      (localization v d) (localization v a)).val.val) = hilbertAt v d a

theorem LocalDouble.detected_of_plane (v : Pl) (f : GroupSp (Fin 1) (Kᵥ v) →* M.G v)
    (h : D.planeSymbol v f) : D.detected := by
  obtain ⟨d,hd,a,ha,ne⟩ := hilbertAt_nontrivial v
  apply D.detected_of_map v f (RankOne.relation (0 : Fin 1) (localization v d) (localization v a))
  exact fun z => ne ((h d hd a ha).symm.trans ((parity_one _).mpr z))

end
end ACSP.Kernel
