import ACSP.ExtendSpecial
import ACSP.AdaptedPrime

/-!
# The split coordinates at the beginning of Proposition 4.6

For a quaternionic plane over a number field, choose one rational
prime t and a simultaneous identification for every embedding above t.
In each factor the rational special subgroup maps into the Siegel Levi.
The entire local special subgroup is the determinant-one Levi.
-/
namespace ACSP.Hermitian.QuaternionModel
open Auxiliary OddDivision Matrix Module Sp SplitUnitary
open scoped Matrix
noncomputable section

variable {F D : Type*} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D) (d : Fin 3 → Fˣ)

def specialPlane :=
  (B.hermitian d).special B.quad.toRingHom (Pi.basisFun D (Fin 3))

variable {P : Type*} [Field P] [NeZero (2:P)] (σ : F →+* P)

abbrev planeAt := (B.localModel σ).hermitian (localDiagonal d σ)

def localSpecial {r : P} (root : r^2 = σ B.a) (nr : r ≠ 0) (nb : σ B.b ≠ 0) :=
  (B.planeAt d σ).special
    (diagonalEmbedding (quaternionSplitting (B.localModel σ) root nr nb))
    (Pi.basisFun (B.Local σ) (Fin 3))

omit [NumberField F] in
theorem plane_maps {r : P} (root : r^2 = σ B.a) (nr : r ≠ 0) (nb : σ B.b ≠ 0)
    {g : (B.hermitian d).group} (hg : g ∈ B.specialPlane d) :
    B.localGroup d σ g ∈ B.localSpecial d σ root nr nb := by
  have h := B.local_special d σ root nr nb (Pi.basisFun D (Fin 3)) hg
  simp_rw [basis_map] at h
  exact h

omit [NumberField F] in
theorem compatible_at {r : P} (root : r^2 = σ B.a) (nr : r ≠ 0) (nb : σ B.b ≠ 0) :
    ∃ e : GroupSp (Fin 3) P ≃* (B.planeAt d σ).group,
    ∃ f : SpecialLinearGroup (Fin 3) P ≃* B.localSpecial d σ root nr nb,
      (∀ X, e (levi (SpecialLinearGroup.toGL X)) = (f X).val) ∧
      ∀ g ∈ B.specialPlane d, ∃ X : SpecialLinearGroup (Fin 3) P,
        B.localGroup d σ g = e (levi (SpecialLinearGroup.toGL X)) := by
  obtain ⟨e,f,h⟩ := simultaneous (B.planeAt d σ) (Pi.basisFun (B.Local σ) (Fin 3))
    (gramMatrix (localDiagonal d σ)) (B.localModel σ) root nr nb
    ((B.localModel σ).gram_eq (localDiagonal d σ))
  refine ⟨e,f,h,fun g hg => ?_⟩
  obtain ⟨X,hX⟩ := f.surjective ⟨_,B.plane_maps d σ root nr nb hg⟩
  exact ⟨X,by rw [h,hX]⟩

theorem split_plane (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), n < t ∧ 3 < t ∧ ℓ ≠ t ∧ SplitAt F t ∧
      Nonempty (Parameters (AlgebraicClosure (ZMod ℓ)) t) ∧
      ∀ σ : F →ₐ[ℚ] ℚ_[t],
        ∃ e : GroupSp (Fin 3) ℚ_[t] ≃* (B.planeAt d σ.toRingHom).group,
        ∀ g ∈ B.specialPlane d, ∃ X : SpecialLinearGroup (Fin 3) ℚ_[t],
          B.localGroup d σ.toRingHom g = e (levi (SpecialLinearGroup.toGL X)) := by
  obtain ⟨t,hp,gt,large,ne,s,params,roots⟩ := B.adapted_prime ℓ n
  refine ⟨t,hp,gt,large,ne,s,params,fun σ => ?_⟩
  obtain ⟨r,h,nr,nb⟩ := roots σ
  obtain ⟨e,_,_,compat⟩ := B.compatible_at d σ.toRingHom h nr nb
  exact ⟨e,compat⟩

end
end ACSP.Hermitian.QuaternionModel
