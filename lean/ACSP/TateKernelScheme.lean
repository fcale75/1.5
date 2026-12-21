import ACSP.FiniteKernelLaw
import ACSP.TateTwoCoordinates

/-! # From a Tate module and its finite kernel scheme to integral coordinates

Only the geometric points of the 2-divisible group are needed. Its
2-torsion is represented by a finite group scheme over the base.
No coordinates or choice of an integral action of the coefficient
ring are part of the comparison. -/
namespace ACSP.TwoLines.LatticeAtTwo
open AlgebraicGeometry CategoryTheory MonObj Matrix FiniteKernel
open scoped Matrix
noncomputable section
variable {R Ω O W : Type} [CommRing R] [Field Ω] [Algebra R Ω] [CommRing O] [Group W]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {T : W →* GL (Fin 2) O}

structure SchemeLattice (τ : W →* (Ω ≃ₐ[R] Ω)) (T : W →* GL (Fin 2) O) where
  X : Type
  [add : AddCommGroup X]
  act : W →* (X ≃ₗ[ℤ] X)
  e : (Fin 2 → O) ≃+ tateSequences X
  equiv : ∀ g v n, (e ((T g).val *ᵥ v)).val n = act g ((e v).val n)
  H : Over (Spec (CommRingCat.of R))
  [grp : GrpObj H]
  [finite : IsFinite H.hom]
  points : (base R Ω ⟶ H) → X
  inj : Function.Injective points
  mul : ∀ x y, points (x*y) = points x + points y
  kernel : ∀ v, (∃ x, points x = v) ↔ v + v = 0
  action : ∀ g x, points (change (τ g).toAlgHom ≫ x) = act g (points x)

attribute [local instance] SchemeLattice.add SchemeLattice.grp SchemeLattice.finite

theorem SchemeLattice.realize (D : SchemeLattice τ T) : Nonempty (TateRealization τ T) := by
  obtain ⟨A,ring,alg,fin,⟨i⟩⟩ := coordinates (H := D.H)
  choose p hp using fun x : killedByTwo D.X => (D.kernel x.val).mpr x.property
  have prod (x y) : p x * p y = p (x+y) := by
    apply D.inj
    rw [D.mul,hp,hp,hp]
    rfl
  refine ⟨{
    X := D.X, act := D.act, e := D.e, equiv := D.equiv,
    A := A, Δ := comult i, P := (FiniteKernel.points i Ω).symm ∘ p,
    sep := (FiniteKernel.points i Ω).symm.injective.comp ?_, law := ?_, galois := ?_ }⟩
  · intro x y h
    exact Subtype.ext ((hp x).symm.trans ((congrArg D.points h).trans (hp y)))
  · intro x y a
    have h := comult_law i (p x) (p y)
    rw [prod] at h
    exact DFunLike.congr_fun h a
  · intro g x y h a
    have eq : change (τ g).toAlgHom ≫ p x = p y := by
      apply D.inj
      rw [D.action,hp,hp,h]
    have f := points_change i (p x) (τ g)
    rw [eq] at f
    exact DFunLike.congr_fun f a

end
end ACSP.TwoLines.LatticeAtTwo
