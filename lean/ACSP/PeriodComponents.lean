import ACSP.BasePeriods

/-! # Components indexed by embeddings of the unramified subfield

Splitting the tensor product transports Frobenius, translation and the
Galois action. Filtration zero is tested at every embedding of the local
field. No invariant calculation over the coefficient field is assumed. -/
namespace ACSP.TwoLines.Period
noncomputable section
open Polynomial TensorProduct Module
attribute [local instance] BasePeriods.ring BasePeriods.domain BasePeriods.charZero
  BasePeriods.alg BasePeriods.add BasePeriods.modW

structure Components {k G L I J : Type} [Field k] [Field L] [Algebra k L]
    (P : BasePeriods k G) (s : I → I) (base : J → I) (R : I → Type)
    [∀ i, CommRing (R i)] [∀ i, Algebra L (R i)]
    (frob : ∀ i, R i →ₐ[L] R (s i)) (shift : ∀ i, R i →ₐ[L] R i)
    (act : ∀ i, G → R i →ₐ[L] R i) (plus : ∀ j, Subalgebra L (R (base j))) where
  onto : Function.Surjective s
  split : (P.B[X] ⊗[k] L) ≃+ (∀ i, R i)
  embedding : I → (P.unramified →ₐ[k] L)
  constants : ∀ (b : P.unramified) (l : L) i,
    split (C b.val ⊗ₜ[k] l) i = algebraMap L (R i) (embedding i b * l)
  frobenius : ∀ t i, split (P.φ.rTensor L t) (s i) = frob i (split t i)
  translation : ∀ t i, split (P.translation.rTensor L t) i = shift i (split t i)
  galois : ∀ t i g, split ((P.galois g).rTensor L t) i = act i g (split t i)
  filtration : ∀ t, (∀ j, split t (base j) ∈ plus j) → P.dR.rTensor L t = 0

namespace Components
variable {k G L I J : Type} [Field k] [Field L] [Algebra k L]
    {s : I → I} {base : J → I} {R : I → Type} [∀ i, CommRing (R i)]
    [∀ i, Algebra L (R i)]
    {frob : ∀ i, R i →ₐ[L] R (s i)} {shift : ∀ i, R i →ₐ[L] R i}
    {act : ∀ i, G → R i →ₐ[L] R i} {plus : ∀ j, Subalgebra L (R (base j))}
    {P : BasePeriods k G} (E : Components P s base R frob shift act plus)
include E

theorem fundamental (x : ∀ i, R i) (f : ∀ i, frob i (x i) = x (s i))
    (h : ∀ i, shift i (x i) = x i) (a : ∀ j, x (base j) ∈ plus j) :
    ∃ l : L, ∀ i, algebraMap L (R i) l = x i := by
  obtain ⟨t,rfl⟩ := E.split.surjective x
  have ft : P.φ.rTensor L t = t := by
    apply E.split.injective
    funext j
    obtain ⟨i,rfl⟩ := E.onto j
    rw [E.frobenius,f]
  have st : P.translation.rTensor L t = t := by
    apply E.split.injective
    funext i
    rw [E.translation,h]
  obtain ⟨l,hl⟩ := P.scalar t ft st (E.filtration t a)
  refine ⟨l,fun i => ?_⟩
  rw [← hl]
  simpa using (E.constants 1 l i).symm

theorem fixed_tensor (t : P.B[X] ⊗[k] L)
    (h : ∀ g, (P.galois g).rTensor L t = t) (i : I) :
    ∃ l : L, algebraMap L (R i) l = E.split t i := by
  classical
  let b := Module.Free.chooseBasis k L
  let c := equivFinsuppOfBasisRight b t
  choose y mem hy using P.fixed_coordinates b t h
  refine ⟨∑ j ∈ c.support, E.embedding i ⟨y j,mem j⟩ * b j,?_⟩
  conv => rhs; rw [coordinate_sum b t]
  rw [map_sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (E.constants ⟨y j, mem j⟩ (b j) i).symm.trans
    (by dsimp only; rw [hy])

theorem fixed (i : I) (x : R i) (h : ∀ g, act i g x = x) :
    ∃ l : L, algebraMap L (R i) l = x := by
  classical
  obtain ⟨t,ht⟩ := E.split.surjective (Pi.single i x)
  have ht' (g : G) : (P.galois g).rTensor L t = t := by
    apply E.split.injective
    funext j
    rw [E.galois,ht]
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same,h]
    · rw [Pi.single_eq_of_ne hj,map_zero]
  simpa only [ht,Pi.single_eq_same] using E.fixed_tensor t ht' i

end Components
end
end ACSP.TwoLines.Period
