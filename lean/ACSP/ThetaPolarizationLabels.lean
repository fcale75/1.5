import ACSP.ThetaFiniteSubgroup

/-! # The geometric labels of the kernel of a polarization -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {X Y H K : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [GrpObj H] (φ : X ⟶ Y) [IsMonHom φ]
    (i : K ⟶ X) [Mono i] (e₀ : base k R ≅ K)
    {A : Type} [AddCommGroup A]
    (u : Multiplicative A ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))

def parameterPoint (k : Type) [Field k] :
    base k k ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 (Spec (CommRingCat.of k)) ≫ 𝟙 _ = Spec.map (𝟙 (CommRingCat.of k))
    rw [Category.comp_id,Spec.map_id])

omit [IsCommMonObj X] in
def affineLabels : Multiplicative A ≃* (base k k ⟶ X) where
  toFun x := (parameterPoint k).hom ≫ u x
  invFun f := u.symm ((parameterPoint k).inv ≫ f)
  left_inv x := by simp
  right_inv f := by simp
  map_mul' x y := by rw [map_mul,comp_mul]

def kernelLabels : (R →ₐ[k] k) ↪ A where
  toFun f := ((affineLabels u).symm (points e₀ k f ≫ i)).toAdd
  inj' := fun _ _ h => (points e₀ k).injective ((cancel_mono i).mp
    ((affineLabels u).symm.injective (Multiplicative.toAdd.injective h)))

theorem KernelDegree.of_polarization (e : base k R ≅ equalizer φ (1 : X ⟶ Y))
    (j : H ⟶ X) [Mono j] [IsMonHom j] [IsFinite H.hom] {n d : ℕ}
    (kernel : j ≫ (φ^n) = 1)
    (rr : ∀ (S : Type) [CommRing S] [Algebra k S] [FiniteDimensional k S],
      Nonempty (base k S ≅ H) → d^2 = Module.finrank k S) :
    KernelDegree (kernelLabels (equalizer.ι φ 1) e u) n d := by
  have kill : (j^n) ≫ φ = (j^n) ≫ (1 : X ⟶ Y) := by
    rw [pow_comp,← comp_pow,kernel,comp_one]
  refine KernelDegree.of_subgroup (equalizer.ι φ 1) j e (affineLabels u) ?_
    (equalizer.lift (j^n) kill) (equalizer.lift_ι _ _) rr
  intro f
  exact (affineLabels u).apply_symm_apply _

end
end ACSP.Inversion
