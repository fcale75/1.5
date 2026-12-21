import ACSP.FiniteKernelLaw
import ACSP.ThetaKernelDegree

/-! # Multiplication between two finite subgroup schemes

The map of coordinate algebras is required to represent multiplication
by n in the ambient group scheme. The law over all test algebras follows
by evaluation on points, including points over nonreduced algebras.
-/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
variable {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S]
    {X H K : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X] [GrpObj H]
    (i : K ⟶ X) (j : H ⟶ X) [Mono j] [IsMonHom j]
    (e : base k S ≅ H) (e₀ : base k R ≅ K)

theorem PowerLaw.of_scheme {n : ℕ}
    (eq : change (IsScalarTower.toAlgHom k R S) ≫ e₀.hom ≫ i = (e.hom ≫ j)^n) :
    PowerLaw k R S n := by
  refine ⟨comult e,?_⟩
  intro D _ _
  let p : (S →ₐ[k] D) ↪ Additive (base k D ⟶ X) :=
    ⟨fun f => .ofMul (points e D f ≫ j),fun _ _ h =>
      (points e D).injective ((cancel_mono j).mp (Additive.ofMul.injective h))⟩
  refine ⟨Additive (base k D ⟶ X),inferInstance,p,
    fun f => .ofMul (points e₀ D f ≫ i),?_,?_⟩
  · intro f g
    change Additive.ofMul (points e D _ ≫ j) = Additive.ofMul _ + Additive.ofMul _
    rw [comult_points,mul_comp,ofMul_mul]
  · intro f
    change Additive.ofMul (points e₀ D _ ≫ i) = n • Additive.ofMul (points e D f ≫ j)
    rw [points_apply,points_apply,change_comp,Category.assoc,Category.assoc,
      Category.assoc,eq,comp_pow,ofMul_pow]

variable {A : Type} [AddCommGroup A] (u : Multiplicative A ≃* (base k k ⟶ X))

/-- Once the original kernel is labelled, the inclusion of the second
kernel supplies its labels. Only the dimension formula is numerical. -/
theorem KernelDegree.of_scheme [FiniteDimensional k S] {n d : ℕ}
    {labels : (R →ₐ[k] k) ↪ A}
    (label : ∀ x, u (.ofAdd (labels x)) = points e₀ k x ≫ i)
    (eq : change (IsScalarTower.toAlgHom k R S) ≫ e₀.hom ≫ i = (e.hom ≫ j)^n)
    (rr : d^2 = Module.finrank k S) : KernelDegree labels n d := by
  let p : (S →ₐ[k] k) ↪ A :=
    ⟨fun f => (u.symm (points e k f ≫ j)).toAdd,fun _ _ h =>
      (points e k).injective ((cancel_mono j).mp
        (u.symm.injective (Multiplicative.toAdd.injective h)))⟩
  refine ⟨S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,p,
    PowerLaw.of_scheme i j e e₀ eq,?_,rr⟩
  intro f
  apply Multiplicative.ofAdd.injective
  apply u.injective
  rw [label,ofAdd_nsmul,map_pow]
  change points e₀ k _ ≫ i = (u (u.symm (points e k f ≫ j)))^n
  rw [MulEquiv.apply_symm_apply,points_apply,points_apply,change_comp,Category.assoc,
    Category.assoc,Category.assoc,eq,comp_pow]

end
end ACSP.Inversion
