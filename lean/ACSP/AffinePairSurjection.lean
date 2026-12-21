import ACSP.AffinePairLifting

/-! # Lifting over an affine open from exactness for two principal opens -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat Opposite TopCat.Presheaf
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens}
variable {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
set_option maxHeartbeats 1000000

theorem affinePairs.onto (h : affinePairs S.X₁) (ex : S.ShortExact) (aff : IsAffineOpen U) :
    Function.Surjective (S.g.hom.app (op U)) := by
  intro x
  let P (V : X.Opens) := ∀ v : V ≤ U, ∃ y, S.g.hom.app (op V) y = restrictOpen x V v
  have emp : P ⊥ := by
    intro v
    exact ⟨0,S.X₃.eq_of_locally_eq' (fun _ : Empty => ⊥) ⊥ (fun _ => 𝟙 _) bot_le _ _
      (fun i => i.elim)⟩
  have down {V W : X.Opens} (w : W ≤ V) (a : P V) (v : V ≤ U) : P W := by
    intro b
    obtain ⟨y,hy⟩ := a v
    exact ⟨restrictOpen y W w,by rw [map_restrict,hy,restrict_restrict]⟩
  let Q (V : X.Opens) := V ≤ U ∧ P V
  have loc (z : X) (hz : z ∈ U) : ∃ V : X.Opens, z ∈ V ∧ Q V := by
    have ep := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).mpr ex.epi_g
    obtain ⟨V,v,⟨y,hy⟩,mem⟩ := (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).mp ep U x z hz
    exact ⟨V,mem,v,fun _ => ⟨y,hy⟩⟩
  have all : Q U := by
    refine affine_pair_induction aff Q ⟨bot_le,emp⟩
      (fun e a => ⟨e.trans a.1,down e a.2 a.1⟩) ?_ loc
    intro V hv f g cov a b
    refine ⟨cov.trans (sup_le a.1 b.1),?_⟩
    intro v
    obtain ⟨y,hy⟩ := a.2 a.1
    obtain ⟨z,hz⟩ := b.2 b.1
    exact pair_lift ex (h V hv f g cov) (X.basicOpen_le f) (X.basicOpen_le g) cov
      (restrictOpen x V v) y z (by rwa [restrict_restrict]) (by rwa [restrict_restrict])
  obtain ⟨y,hy⟩ := all.2 le_rfl
  refine ⟨y,?_⟩
  change S.g.hom.app (op U) y = S.X₃.obj.map (𝟙 (op U)) x at hy
  rwa [S.X₃.obj.map_id,ConcreteCategory.id_apply] at hy

theorem affinePairs.quotient (h : affinePairs S.X₁) (ex : S.ShortExact)
    [TopCat.Sheaf.IsFlasque S.X₂] : affinePairs S.X₃ := by
  intro V hv f g _ x
  have aff : IsAffineOpen (X.basicOpen f ⊓ X.basicOpen g) := by
    rw [← X.basicOpen_mul]
    exact hv.basicOpen _
  obtain ⟨y,rfl⟩ := h.onto ex aff x
  obtain ⟨z,hz⟩ := (AddCommGrpCat.epi_iff_surjective
    (S.X₂.obj.map (homOfLE (inf_le_left : X.basicOpen f ⊓ X.basicOpen g ≤ X.basicOpen f)).op)).mp
      inferInstance y
  refine ⟨S.g.hom.app _ z,0,?_⟩
  rw [← map_restrict]
  unfold restrictOpen TopCat.Presheaf.restrict
  rw [hz,map_zero,sub_zero]

end
end ACSP.Inversion.ProjectivePair.Cech

