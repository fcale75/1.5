import ACSP.PointImageEvaluation

/-! # Evaluation remains an epimorphism at every level -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Z : Scheme.{0}} {z : Z ⟶ X} {f g h : X ⟶ X} {L : X.Modules}
    {N : Z.Modules}

set_option maxHeartbeats 800000

namespace PointImage

theorem bottom (N : Z.Modules) : Subsingleton Γ(N,⊥) := by
  let F : TopCat.Sheaf Ab Z := ⟨N.presheaf,N.isSheaf⟩
  exact ⟨fun x y => F.eq_of_locally_eq' (fun _ : Empty => ⊥) ⊥
    (fun _ => 𝟙 _) bot_le x y (fun i => i.elim)⟩

variable [Subsingleton Z] (t : Z)
include t in
theorem away (N : Z.Modules) (U : X.Opens) (h : z t ∉ U) :
    Subsingleton Γ((pushforward z).obj N,U) := by
  have e : z ⁻¹ᵁ U = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact (h (Subsingleton.elim x t ▸ (show z x ∈ U from hx))).elim
  change Subsingleton Γ(N,z ⁻¹ᵁ U)
  rw [e]
  exact bottom N

include t in
theorem generated (z : Z ⟶ X) (N : Z.Modules) (U : X.Opens) :
    Function.Surjective (((pushforward z).obj N).presheaf.map (homOfLE
      (show U ≤ ⊤ from le_top)).op) := by
  by_cases h : z t ∈ U
  · have e : z ⁻¹ᵁ U = ⊤ := by
      apply top_unique
      intro x _
      exact (Subsingleton.elim t x ▸ h : z x ∈ U)
    have surj (V : Z.Opens) (hv : V = ⊤) :
        Function.Surjective (N.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op) := by
      subst V
      change Function.Surjective (N.presheaf.map (𝟙 _))
      rw [N.presheaf.map_id]
      exact Function.surjective_id
    exact surj _ e
  intro x
  exact ⟨0,(away t N U h).elim _ _⟩

include t in
theorem value_epi (b : L ⟶ (pushforward z).obj N) [Epi b] (v : z ≫ f = z) :
    Epi (value b v) := by
  constructor
  intro M r s eq
  have a : (pushforward f).map r = (pushforward f).map s := by
    have : IsIso (act v N) := by unfold act; infer_instance
    apply (cancel_epi (b ≫ act v N)).mp
    rw [← value_unit,Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp,eq]
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  obtain ⟨y,rfl⟩ := generated t z N U x
  have he : r.app ⊤ y = s.app ⊤ y :=
    congrArg (fun m : (pushforward f).obj ((pushforward z).obj N) ⟶
      (pushforward f).obj M => m.app ⊤ y) a
  let j := (homOfLE (show U ≤ ⊤ from le_top)).op
  have nat (m : (pushforward z).obj N ⟶ M) :
      m.app U (((pushforward z).obj N).presheaf.map j y) = M.presheaf.map j (m.app ⊤ y) :=
    congrArg (fun l : Γ((pushforward z).obj N,⊤) ⟶ Γ(M,U) => l y)
      (m.mapPresheaf.naturality j)
  exact (nat r).trans ((congrArg (M.presheaf.map j) he).trans (nat s).symm)

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech

