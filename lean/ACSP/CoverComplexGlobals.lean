import ACSP.CoverComplexInsert

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) (M : X.Modules)

def aug : Sections p M ⊤ →ₗ[k] family p W M :=
  LinearMap.pi fun J => if J.card = 1 then restrict p M le_top else 0

omit [DecidableEq ι] in
theorem aug_apply (s : Sections p M ⊤) (J : Finset ι) (h : J.card = 1) :
    aug p W M s J = restrict p M le_top s := by
  simp only [aug,LinearMap.pi_apply,ite_eq_left h]

omit [DecidableEq ι] in
theorem aug_faces (s : Sections p M ⊤) : aug p W M s ∈ faces p W M 1 := by
  intro J h
  simp only [aug,LinearMap.pi_apply,ite_eq_right h,LinearMap.zero_apply]

omit [DecidableEq ι] in
theorem singleton_cover (cov : LineAtlas.Covers W) :
    (⊤ : X.Opens) ≤ ⨆ i : ι, patch W {i} := by
  intro x _
  obtain ⟨i,m⟩ := cov x
  exact Opens.mem_iSup.mpr ⟨i,by rw [patch_one]; exact m⟩

omit [DecidableEq ι] in
theorem aug_injective (cov : LineAtlas.Covers W) : Function.Injective (aug p W M) := by
  intro x y h
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  refine F.eq_of_locally_eq' (fun i : ι => patch W {i}) ⊤ (fun _ => homOfLE le_top)
    (singleton_cover W cov) x y (fun i => ?_)
  have a := congrFun h {i}
  rw [aug_apply _ _ _ _ _ (Finset.card_singleton _),aug_apply _ _ _ _ _ (Finset.card_singleton _)] at a
  exact a

theorem glue [CharP k 2] (cov : LineAtlas.Covers W) :
    cycles p W M 1 ≤ LinearMap.range (aug p W M) := by
  intro x hx
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  have h : TopCat.Presheaf.IsCompatible M.presheaf (fun i : ι => patch W {i}) (fun i => x {i}) := by
    intro i j
    let U := patch W {i} ⊓ patch W {j}
    have b : U ≤ W j := inf_le_right.trans (patch_one W j).le
    have e := inserted_sum p W M hx (Finset.card_singleton i)
      (show U ≤ patch W {i} from inf_le_left) b
    rw [Finset.sum_singleton] at e
    exact e.symm.trans (entry_eq p W M x _ inf_le_right (by simp))
  obtain ⟨z,hz⟩ := (F.existsUnique_gluing' (fun i : ι => patch W {i}) ⊤
    (fun _ => homOfLE le_top) (singleton_cover W cov) (fun i => x {i}) h).exists
  refine ⟨z,?_⟩
  funext J
  by_cases e : J.card = 1
  · rw [aug_apply p W M _ _ e]
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e
    exact hz i
  rw [aug_faces p W M z J e,hx.1 J e]

end
end ACSP.Polarization.Finiteness.CoverComplex
