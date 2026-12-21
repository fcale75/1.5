import ACSP.SheafCechAction

/-! # Evaluation of sections in a local frame at a rational point -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {M : X.Modules}
    {D : Atlas X s o}

theorem point_scalars {U : X.Opens} (aff : IsAffineOpen U)
    (z : Spec (CommRingCat.of k) ⟶ Spec Γ(X,U)) (rat : (z ≫ aff.fromSpec) ≫ p = 𝟙 _)
    (a : k) : (Spec.preimage z).hom (scalars p U a) = a := by
  let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  have e : b ≫ Spec.preimage z = 𝟙 _ := by
    apply Spec.map_injective
    unfold b
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_comp,Spec.map_comp,
      ← aff.fromSpec_toSpecΓ,Category.assoc,Category.assoc aff.fromSpec,
      ← Scheme.toSpecΓ_naturality_assoc,← SpecMap_ΓSpecIso_hom,
      ← Spec.map_comp,Iso.inv_hom_id,Spec.map_id,Category.comp_id,
      ← Category.assoc,rat]
  exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom a) e

structure BasisAtZero (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules) (D : Atlas X s o) where
  point : Spec (CommRingCat.of k) ⟶ Spec Γ(X,D.U o)
  rat : (point ≫ (D.affine o).fromSpec) ≫ p = 𝟙 _
  fixed : (point ≫ (D.affine o).fromSpec) ≫ s = point ≫ (D.affine o).fromSpec
  τ : term p M D {o}
  basis : Function.Bijective (fun a : Γ(X,D.U o) => scale p M D a τ)

variable (B : BasisAtZero p M D)

def coordinates : term p M D {o} ≃ Γ(X,D.U o) :=
  (Equiv.ofBijective _ B.basis).symm

theorem coordinates_scale (a : Γ(X,D.U o)) :
    coordinates B (scale p M D a B.τ) = a :=
  (Equiv.ofBijective _ B.basis).symm_apply_apply a

theorem expansion (x : term p M D {o}) :
    scale p M D (coordinates B x) B.τ = x :=
  (Equiv.ofBijective _ B.basis).apply_symm_apply x

theorem coordinates_add (x y : term p M D {o}) :
    coordinates B (x+y) = coordinates B x + coordinates B y := by
  apply B.basis.injective
  change scale p M D _ _ = scale p M D _ _
  rw [expansion]
  have e : ∀ a b, scale p M D (a+b) B.τ = scale p M D a B.τ + scale p M D b B.τ := by
    intros
    simp only [scale,map_add,add_smul]
  rw [e,expansion,expansion]

theorem coordinates_smul (a : k) (x : term p M D {o}) :
    coordinates B (a • x) = scalars p (D.U o) a * coordinates B x := by
  apply B.basis.injective
  change scale p M D _ _ = scale p M D _ _
  rw [expansion,← scale_mul,expansion]
  change scalars p (region D {o}) a • x = _
  unfold scale
  rw [scalar_res]

def fiber : term p M D {o} →ₗ[k] k where
  toFun x := (Spec.preimage B.point).hom (coordinates B x)
  map_add' x y := by rw [coordinates_add,map_add]
  map_smul' a x := by
    rw [coordinates_smul,map_mul,point_scalars _ _ B.rat]
    rfl

theorem fiber_scale (a : Γ(X,D.U o)) :
    fiber B (scale p M D a B.τ) = (Spec.preimage B.point).hom a :=
  congrArg (Spec.preimage B.point).hom (coordinates_scale B a)

end
end ACSP.Inversion.ProjectivePair.Cech
