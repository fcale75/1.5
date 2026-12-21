import ACSP.ThetaSchemePower

/-! # Kernel degree from a finite subgroup and the geometric multiplication map -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {X H K : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X] [GrpObj H]
    (i : K ⟶ X) (j : H ⟶ X) [Mono j] [IsMonHom j]
    (e₀ : base k R ≅ K)
    {A : Type} [AddCommGroup A] (u : Multiplicative A ≃* (base k k ⟶ X))

theorem KernelDegree.of_subgroup [IsFinite H.hom] {n d : ℕ}
    {labels : (R →ₐ[k] k) ↪ A}
    (label : ∀ x, u (.ofAdd (labels x)) = points e₀ k x ≫ i)
    (m : H ⟶ K) (eq : m ≫ i = j^n)
    (rr : ∀ (S : Type) [CommRing S] [Algebra k S] [FiniteDimensional k S],
      Nonempty (base k S ≅ H) → d^2 = Module.finrank k S) : KernelDegree labels n d := by
  obtain ⟨S,_,_,_,⟨e⟩⟩ := coordinates (R := k) (H := H)
  let g : R →ₐ[k] S := (points e₀ S).symm (e.hom ≫ m)
  let _ : Algebra R S := g.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x =>
    (g.commutes x).symm)
  refine KernelDegree.of_scheme i j e e₀ u label ?_ (rr S ⟨e⟩)
  have fact : points e₀ S g = e.hom ≫ m := (points e₀ S).apply_symm_apply _
  rw [points_apply] at fact
  change change g ≫ e₀.hom ≫ i = _
  rw [← Category.assoc,fact,Category.assoc,eq,comp_pow]

end
end ACSP.Inversion
