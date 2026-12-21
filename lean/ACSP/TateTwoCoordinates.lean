import ACSP.TateFirstProjection
import ACSP.TwoTorsionCoordinates

/-!
# Integral coordinates from the Tate module of a 2-divisible group

The comparison with the lattice need only be additive. We use no
extension of the coefficient-ring action to the integral group.
-/
namespace ACSP.TwoLines.LatticeAtTwo
open Matrix TensorProduct
open Algebra.TensorProduct (productMap)
open scoped Matrix
noncomputable section

variable {X O : Type} [AddCommGroup X] [CommRing O]

theorem firstEmbedding (e : (Fin 2 → O) ≃+ tateSequences X) :
    ∃ f : (Fin 2 → ModTwo O) →+ killedByTwo X, Function.Injective f ∧
      ∀ v, f (modTwo O ∘ v) = firstPoint (e v) := by
  have onto (x : Fin 2 → ModTwo O) : ∃ v : Fin 2 → O, modTwo O ∘ v = x := by
    choose v hv using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨v,funext hv⟩
  choose lift hl using fun x => onto x
  let p := fun x => firstPoint (e (lift x))
  have eq (v : Fin 2 → O) : p (modTwo O ∘ v) = firstPoint (e v) :=
    (firstPoint_eq e _ _).mpr (hl _)
  let f : (Fin 2 → ModTwo O) →+ killedByTwo X := {
    toFun := p
    map_zero' := by
      have h := eq 0
      simpa only [map_zero,show modTwo O ∘ (0 : Fin 2 → O) = 0 from
        funext fun _ => map_zero _] using h
    map_add' := by
      intro x y
      obtain ⟨v,rfl⟩ := onto x
      obtain ⟨w,rfl⟩ := onto y
      rw [show modTwo O ∘ v + modTwo O ∘ w = modTwo O ∘ (v+w) from
        funext fun i => (map_add (modTwo O) (v i) (w i)).symm,eq,eq,eq,map_add,map_add] }
  refine ⟨f,?_,eq⟩
  intro x y h
  exact (hl x).symm.trans (((firstPoint_eq e _ _).mp h).trans (hl y))

variable {W R Ω : Type} [Group W] [CommRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {T : W →* GL (Fin 2) O}

/-- The geometric points of a 2-divisible group, the action on these
points, an identification of its Tate module and the finite coordinate
algebra of the kernel of multiplication by two. -/
structure TateRealization (τ : W →* (Ω ≃ₐ[R] Ω)) (T : W →* GL (Fin 2) O) where
  X : Type
  [add : AddCommGroup X]
  act : W →* (X ≃ₗ[ℤ] X)
  e : (Fin 2 → O) ≃+ tateSequences X
  equiv : ∀ g v n, (e ((T g).val *ᵥ v)).val n = act g ((e v).val n)
  A : Type
  [ring : CommRing A]
  [algebra : Algebra R A]
  [finite : Module.Finite R A]
  Δ : A →ₐ[R] A ⊗[R] A
  P : killedByTwo X → A →ₐ[R] Ω
  sep : Function.Injective P
  law : ∀ x y a, productMap (P x) (P y) (Δ a) = P (x+y) a
  galois : ∀ g (x y : killedByTwo X), act g x.val = y.val → ∀ a, τ g (P x a) = P y a

attribute [local instance] TateRealization.add TateRealization.ring
  TateRealization.algebra TateRealization.finite

theorem TateRealization.torsion (C : TateRealization τ T) :
    Nonempty (TorsionPoints τ T) := by
  obtain ⟨f,inj,eq⟩ := firstEmbedding C.e
  refine ⟨{ A := C.A, Δ := C.Δ, P := C.P ∘ f, sep := C.sep.comp inj,
            law := ?_, equiv := ?_ }⟩
  · intro x y a
    simp only [Function.comp_apply,map_add,C.law]
  · intro g x
    apply C.galois
    choose v hv using fun i => Ideal.Quotient.mk_surjective (x i)
    rw [← show modTwo O ∘ v = x from funext hv,← matrix_map,eq,eq]
    exact (C.equiv g v 1).symm

end
end ACSP.TwoLines.LatticeAtTwo
