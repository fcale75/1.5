import ACSP.PrincipalSectionsSplit

/-! # Quasi-coherent sheaves on arbitrary schemes are acyclic on affine opens -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat Opposite TopCat.Presheaf
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens}

set_option maxHeartbeats 1400000

theorem coprime_of_two_opens (h : IsAffineOpen U) (f g : Γ(X,U))
    (cover : U ≤ X.basicOpen f ⊔ X.basicOpen g) : IsCoprime f g := by
  have span : Ideal.span ({f,g} : Set Γ(X,U)) = ⊤ := by
    apply h.self_le_iSup_basicOpen_iff.mp
    exact cover.trans (sup_le (le_iSup (fun a : ({f,g} : Set Γ(X,U)) => X.basicOpen a.val)
      ⟨f,by simp⟩) (le_iSup (fun a : ({f,g} : Set Γ(X,U)) => X.basicOpen a.val) ⟨g,by simp⟩))
  exact Ideal.mem_span_pair.mp (span.symm ▸ (Submodule.mem_top : (1 : Γ(X,U)) ∈ (⊤ : Ideal Γ(X,U))))

theorem pair_of_intersection (M : X.Modules) {A : X.Opens} (a : A ≤ V) (b : A ≤ W)
    (eq : A = V ⊓ W)
    (split : ∀ x : Γ(M,A), ∃ (v : Γ(M,V)) (w : Γ(M,W)),
      M.presheaf.map (homOfLE a).op v - M.presheaf.map (homOfLE b).op w = x) :
    pairExact ((additiveSheaf X).obj M) V W := by
  subst A
  exact split

theorem quasicoherent_pairs (M : X.Modules) [M.IsQuasicoherent] :
    affinePairs ((additiveSheaf X).obj M) := by
  intro U aff f g cover
  have co := coprime_of_two_opens aff f g cover
  rw [← aff.fromSpec_image_basicOpen f,← aff.fromSpec_image_basicOpen g]
  have r : (M.restrict aff.fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor aff.fromSpec M
  refine pair_of_intersection M
    (aff.fromSpec.image_mono (PrimeSpectrum.basicOpen_mul_le_left f g))
    (aff.fromSpec.image_mono (PrimeSpectrum.basicOpen_mul_le_right f g)) ?_ ?_
  · rw [aff.fromSpec_image_basicOpen,aff.fromSpec_image_basicOpen,
      aff.fromSpec_image_basicOpen,X.basicOpen_mul]
  · exact principal_split (R := Γ(X,U)) (M.restrict aff.fromSpec) f g co

theorem affineAcyclic_of_quasicoherent (M : X.Modules) [M.IsQuasicoherent] :
    affineAcyclic M :=
  affineAcyclic_of_pairs (quasicoherent_pairs M)

end
end ACSP.Inversion.ProjectivePair.Cech

