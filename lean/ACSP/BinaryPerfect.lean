import ACSP.NormalPlane
import ACSP.LastCoordinate

/-! # Testing quadratic characters on the subgroup fixing the last vector -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField
noncomputable section
variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B : QuaternionModel F D) (hd : B.definite) (norms : PositiveNorms F)
    {σ : F →+* ℝ}

include hd norms in
theorem perfect_by_subspace (d : I ⊕ J → Fˣ) {i j : I} (ne : j ≠ i)
    (neg : σ (d (.inl i)).val < 0) (positive : ∀ k, k ≠ Sum.inl i → d k = 1)
    (size : 2 < Fintype.card (I ⊕ J))
    (cong : QuadraticCongruence (diagonal B (d ∘ Sum.inl))) :
    Group.IsPerfect (B.hermitian d).group := by
  have : Nontrivial I := ⟨_,_,ne⟩
  have : Nontrivial (I ⊕ J) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases iso : ∃ z, (B.hermitian d).h z z = 0 ∧ z ≠ 0
  · exact (B.isometry_normal d (Isotropic.normal B d iso)).1
  have norm := norms.model hd σ
  have pos : 0 < σ (d (.inl j)).val := by
    rw [positive _ (fun h => ne (Sum.inl.inj h)),Units.val_one,map_one]
    exact zero_lt_one
  have dense := (strong_indefinite (d := d ∘ Sum.inl) (i := i) (j := j) norm neg pos).dense
  apply rational_perfect_quadratic (d := d) (i := .inl i) (j := .inl j) hd norms size neg pos
  intro f two
  have kills := quadratic_trivial dense (dense_commutator B (d ∘ Sum.inl) norm) cong
    (f.comp (B.block d)) (fun g => two _)
  have all := B.normal_block d ne positive hd norm (fun x nx eq => iso ⟨x,eq,nx⟩) f.ker
    (by rintro _ ⟨g,rfl⟩; exact kills g)
  exact ⟨⊤,fun x _ => MonoidHom.mem_ker.mp (by rw [all]; trivial)⟩

include hd norms in
theorem perfect_by_binary (d : Fin 3 → Fˣ) (neg : σ (d 0).val < 0)
    (positive : ∀ k, k ≠ 0 → d k = 1)
    (cong : QuadraticCongruence (diagonal B (firstTwo d))) :
    Group.IsPerfect (B.hermitian d).group := by
  have h : ∀ k, k ≠ Sum.inl (0 : Fin 2) → (d ∘ axes) k = 1 := by
    intro k hk
    exact positive _ (fun eq => hk (axes.injective eq))
  have := perfect_by_subspace B hd norms (d ∘ axes) (i := 0) (j := 1)
    (by decide) (σ := σ) neg h (by decide) cong
  exact Group.IsPerfect.ofSurjective (f := (B.reindex d axes).symm.toMonoidHom)
    (B.reindex d axes).symm.surjective

end
end ACSP.Arithmetic.FiniteIsometries
