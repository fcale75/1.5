import ACSP.PlaneTrace
import ACSP.PairExtension

/-! # A basis of a composition algebra after extending the field

Use the trace pairing to extend each dual coordinate to the larger
algebra. Thus the images of a basis are still independent.
-/
namespace ACSP.Cayley.Composition
open Module
noncomputable section

variable {F V K O : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    [Field K] [CharZero K] [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)
    (dim : finrank F V = finrank K O) (nd : M.Nondegenerate)

def traceForm (M : Composition F V) : V →ₗ[F] V →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => M.re (x * y))
    (by intro x y z; rw [add_mul,M.re_add])
    (by intro a y z; rw [smul_mul_assoc,M.re_smul,smul_eq_mul])
    (by intro x y z; rw [mul_add,M.re_add])
    (by intro a y z; rw [mul_smul_comm,M.re_smul,smul_eq_mul])

namespace Extension
include nd e in
theorem dual (φ : V →ₗ[F] F) :
    ∃ ψ : O →ₗ[K] K, ∀ x, ψ (e.ι x) = σ (φ x) := by
  have onto : Function.Surjective M.traceForm := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap_self])).mp
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact nd x (fun y => LinearMap.congr_fun hx y)
  obtain ⟨v,rfl⟩ := onto φ
  exact ⟨N.traceForm (e.ι v),fun x => by
    change N.re (e.ι v * e.ι x) = σ (M.re (v*x))
    rw [← e.mul,e.real]⟩

include e dim nd in
theorem bases :
    ∃ b : Basis (Fin (finrank F V)) K O, ∀ i, b i = e.ι (finBasis F V i) := by
  let b := finBasis F V
  let v := fun i => e.ι (b i)
  have ind : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a zero j
    obtain ⟨ψ,hψ⟩ := e.dual nd (b.coord j)
    have h := congrArg ψ zero
    simp [map_sum,v,hψ,Basis.coord_apply,Finsupp.single_apply] at h
    exact h
  have : NeZero (finrank F V) := ⟨finrank_pos.ne'⟩
  have span := ind.span_eq_top_of_card_eq_finrank ((Fintype.card_fin _).trans dim)
  exact ⟨Basis.mk ind span.ge,fun i => Basis.mk_apply ind span.ge i⟩

variable {W : Type} [AddCommGroup W] [Module K W]

include e dim nd in
theorem lift_linear (f : V →ₛₗ[σ] W) :
    ∃ g : O →ₗ[K] W, ∀ x, g (e.ι x) = f x := by
  obtain ⟨b,hb⟩ := e.bases dim nd
  let a := finBasis F V
  let g := b.constr K (fun i => f (a i))
  have h : g.comp e.ι = f := by
    apply a.ext
    intro i
    rw [LinearMap.comp_apply,show e.ι (a i) = b i from (hb i).symm]
    exact b.constr_basis K _ i
  exact ⟨g,LinearMap.congr_fun h⟩

include e dim nd in
theorem linear_ext {g h : O →ₗ[K] W} (same : ∀ x, g (e.ι x) = h (e.ι x)) : g = h := by
  obtain ⟨b,hb⟩ := e.bases dim nd
  exact b.ext fun i => by rw [hb,same]

end Extension
end
end ACSP.Cayley.Composition
