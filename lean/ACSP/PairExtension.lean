import ACSP.OpenDivision
import ACSP.QuaternionChange

/-! # Recovering the rational quaternion algebra with prescribed local division -/
namespace ACSP.Cayley.Composition
open QuaternionAlgebra Hermitian
open scoped Quaternion
noncomputable section

variable {F O K A : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [Field K] [NonAssocRing A] [Module K A] [StarRing A]

structure Extension (C : Composition F O) (D : Composition K A) (σ : F →+* K) where
  ι : O →ₛₗ[σ] A
  one : ι 1 = 1
  conj : ∀ x, ι (star x) = star (ι x)
  mul : ∀ x y, ι (x * y) = ι x * ι y

namespace Extension
variable {C : Composition F O} {D : Composition K A} {σ : F →+* K}
    (e : Extension C D σ) [Nontrivial A] [CharZero K]

omit [CharZero K] in
theorem norm (x : O) : σ (C.norm x) = D.norm (e.ι x) := by
  apply smul_left_injective K (one_ne_zero : (1 : A) ≠ 0)
  dsimp only
  have h := congrArg e.ι (C.norm_eq x)
  rw [e.mul,e.conj,D.norm_eq,map_smulₛₗ,e.one] at h
  exact h.symm

theorem real (x : O) : σ (C.re x) = D.re (e.ι x) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  apply smul_left_injective K (one_ne_zero : (1 : A) ≠ 0)
  dsimp only
  have h := congrArg e.ι (C.trace x)
  rw [map_add,e.conj,D.trace,map_smulₛₗ,e.one,map_mul,map_ofNat] at h
  exact h.symm

theorem pure (x : O) : e.ι (C.pure x) = D.pure (e.ι x) := by
  rw [Composition.pure,Composition.pure,map_sub,map_smulₛₗ,e.real,e.one]

theorem second (x y : O) : e.ι (C.second x y) = D.second (e.ι x) (e.ι y) := by
  rw [Composition.second,Composition.second,map_add,map_smulₛₗ,e.pure,e.pure]
  simp only [coefficient,map_div₀,map_sub,map_add,map_mul,map_ofNat,e.norm,e.pure]

variable [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]

theorem parameters {x y : O} (h : D.division (e.ι x) (e.ι y)) :
    ∃ (hx : C.norm (C.pure x) ≠ 0), C.norm (C.second x y) ≠ 0 ∧
      let P := C.generators x y hx
      NoZeroDivisors ℍ[K,σ P.a,σ P.b] := by
  unfold division at h
  rw [← e.pure,← e.second,← e.norm,← e.norm] at h
  obtain ⟨u,v,div⟩ := h
  refine ⟨fun he => u (by rw [he,map_zero]),fun he => v (by rw [he,map_zero]),?_⟩
  change NoZeroDivisors ℍ[K,σ (-C.norm (C.pure x)),σ (-C.norm (C.second x y))]
  rw [map_neg,map_neg]
  exact div

end Extension

namespace Pair
variable {C : Composition F O} (P : C.Pair)

def model : QuaternionModel F ℍ[F,P.a,P.b] where
  a := P.a
  b := P.b
  equiv := AlgEquiv.refl
  conj _ := rfl

theorem global_division (σ : F →+* K) (h : NoZeroDivisors ℍ[K,σ P.a,σ P.b]) :
    NoZeroDivisors ℍ[F,P.a,P.b] := by
  let f : ℍ[F,P.a,P.b] →+* ℍ[K,σ P.a,σ P.b] := P.model.mapCoefficients σ
  have inj : Function.Injective f := by
    intro a b e
    exact QuaternionAlgebra.ext (σ.injective (congrArg (fun z : ℍ[K,σ P.a,σ P.b] => z.re) e))
      (σ.injective (congrArg (fun z : ℍ[K,σ P.a,σ P.b] => z.imI) e)) (σ.injective (congrArg (fun z : ℍ[K,σ P.a,σ P.b] => z.imJ) e))
      (σ.injective (congrArg (fun z : ℍ[K,σ P.a,σ P.b] => z.imK) e))
  exact inj.noZeroDivisors f (map_zero _) (map_mul _)

@[instance_reducible] def divisionRing [NoZeroDivisors ℍ[F,P.a,P.b]] : DivisionRing ℍ[F,P.a,P.b] := by
  let : IsDomain ℍ[F,P.a,P.b] := NoZeroDivisors.to_isDomain _
  exact divisionRingOfFiniteDimensional F _

end Pair
end
end ACSP.Cayley.Composition
