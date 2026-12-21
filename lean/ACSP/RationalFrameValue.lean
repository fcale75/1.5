import ACSP.SectionGeneration

/-! # The value in the chosen fiber is nonzero exactly at a local frame -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {M : X.Modules} {U V : Y.Opens}

variable {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o}
    (B : BasisAtZero p M D)

def BasisAtZero.basePoint : X := origin (B.point ≫ (D.affine o).fromSpec)

theorem BasisAtZero.basic (a : Γ(X,D.U o)) :
    B.basePoint ∈ X.basicOpen a ↔ (Spec.preimage B.point).hom a ≠ 0 := by
  change B.point (IsLocalRing.closedPoint k) ∈ (D.affine o).fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  erw [IsAffineOpen.fromSpec_preimage_basicOpen,PrimeSpectrum.mem_basicOpen]
  have e : B.point (IsLocalRing.closedPoint k) =
      PrimeSpectrum.comap (Spec.preimage B.point).hom (IsLocalRing.closedPoint k) :=
    congrArg (fun f : Spec (CommRingCat.of k) ⟶ Spec Γ(X,D.U o) =>
      f (IsLocalRing.closedPoint k)) (Spec.map_preimage B.point).symm
  erw [e,PrimeSpectrum.comap_asIdeal]
  change (Spec.preimage B.point).hom a ∉ IsLocalRing.maximalIdeal k ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem BasisAtZero.inside : B.basePoint ∈ region D {o} := by
  rw [region_singleton,← X.basicOpen_of_isUnit (isUnit_one (M := Γ(X,D.U o)))]
  exact (B.basic _).mpr (by rw [map_one]; exact one_ne_zero)

theorem BasisAtZero.nonzero_iff
    (frame : LocalFrameMap.FrameOn M (region D {o}) B.τ)
    (x : term p M D {o}) : fiber B x ≠ 0 ↔ GeneratesNear M B.basePoint x := by
  obtain ⟨a,rfl⟩ := B.basis.surjective x
  change fiber B (scale p M D a B.τ) ≠ 0 ↔ GeneratesNear M B.basePoint (scale p M D a B.τ)
  rw [fiber_scale,← B.basic]
  unfold scale
  rw [generates_basic frame,Scheme.basicOpen_res]
  exact ⟨fun h => ⟨B.inside,h⟩,fun h => h.2⟩

end
end ACSP.Inversion.ProjectivePair.Cech
