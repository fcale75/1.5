import ACSP.ExtendIsometry

/-!
# The rational special subgroup under change of coefficients

The same diagram works for the initial basis and for each basis
chosen during the two-reflection argument.
-/
namespace ACSP.Hermitian
open Matrix Module Form

variable {I D A K L : Type*} [Fintype I] [DecidableEq I] [Ring D] [Ring A]
    [CommRing K] [CommRing L] (f : D →+* A) (ρ : K →+* L) (ι : K →+* D) (κ : L →+* A)
    (square : ∀ x, f (ι x) = κ (ρ x))

omit [Fintype I] [DecidableEq I] in
include square in
theorem combine_local (v : Fin 3 → I → D) (M : SpecialLinearGroup (Fin 3) K) (j : Fin 3) :
    f ∘ combine ι v M.val j =
      combine κ (fun i => f ∘ v i) (SpecialLinearGroup.map ρ M).val j := by
  funext l
  simp only [combine,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    map_sum,map_mul,square]
  rfl

variable [StarRing D] [StarRing A] {H : Form D (I → D)} {J : Form A (I → A)}
    (compat : ∀ x y, J.h (f ∘ x) (f ∘ y) = f (H.h x y))

include square in
theorem extend_special (v : Fin 3 → I → D) {g : H.group} (hg : g ∈ H.special ι v) :
    extendGroup f compat g ∈ J.special κ (fun i => f ∘ v i) := by
  obtain ⟨M,h⟩ := hg
  refine ⟨SpecialLinearGroup.map ρ M,fun j => ?_⟩
  rw [extendGroup_point,h,combine_local f ρ ι κ square]

namespace QuaternionModel
open SplitUnitary
variable {F P : Type*} [Field F] [Field P] [NeZero (2:P)] [Algebra F D]
    (B : QuaternionModel F D) (d : I → Fˣ) (σ : F →+* P)
    {r : P} (root : r^2 = σ B.a) (nr : r ≠ 0) (nb : σ B.b ≠ 0)

noncomputable def localGroup :
    (B.hermitian d).group →* ((B.localModel σ).hermitian (localDiagonal d σ)).group :=
  extendGroup (B.toLocal σ) (B.local_form d σ)

theorem local_special (v : Fin 3 → I → D) {g : (B.hermitian d).group}
    (hg : g ∈ (B.hermitian d).special B.quad.toRingHom v) :
    B.localGroup d σ g ∈ ((B.localModel σ).hermitian (localDiagonal d σ)).special
      (diagonalEmbedding (quaternionSplitting (B.localModel σ) root nr nb))
      (fun i => B.toLocal σ ∘ v i) :=
  extend_special (B.toLocal σ) (B.extendQuad σ root) B.quad.toRingHom _
    (B.local_diagonal σ root nr nb) (B.local_form d σ) v hg

end QuaternionModel
end ACSP.Hermitian
