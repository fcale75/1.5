import ACSP.DihedralAdeleTrace

/-! # Extension of rational identities between functions of adelic entries -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Classical
noncomputable section
open Picard.Sim.Away.Quadratic
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "b" => integralBasis F
local notation "j" => algebraMap F 𝔸ᶠ[F]

def adelicEntries (L : (I → F) →+ (J → ℚ)) : (I → 𝔸ᶠ[F]) →+ (J → 𝔸ᶠ[ℚ]) where
  toFun := extendEntries L
  map_zero' := by funext r; simp [extendEntries]
  map_add' := by intro x y; funext r; simp [extendEntries,Finset.sum_add_distrib]

theorem extendEntries_linear (L : (I → F) →+ (J → ℚ)) (s : S) (z : I → A) (r : J) :
    extendEntries L (fun i => adelicScalar F s * z i) r = s * extendEntries L z r := by
  simp only [extendEntries,extendScalar_linear,Finset.mul_sum]

theorem entries_ext (f g : (I → 𝔸ᶠ[F]) →+ 𝔸ᶠ[ℚ])
    (linF : ∀ s z, f (fun i => adelicScalar F s * z i) = s * f z)
    (linG : ∀ s z, g (fun i => adelicScalar F s * z i) = s * g z)
    (rat : ∀ z : I → F, f (fun i => (j) (z i)) = g (fun i => (j) (z i))) :
    f = g := by
  apply AddMonoidHom.ext
  intro z
  have step (i : I) (x : A) : f (Pi.single i x) = g (Pi.single i x) := by
    let w := fun r => extendScalar ((b).coord r) x
    let y := fun r (l : I) => adelicScalar F (w r) * (j) ((Pi.single i ((b) r) : I → F) l)
    have eq : Pi.single i x = ∑ r, y r := by
      funext l
      rw [Finset.sum_apply]
      by_cases e : l = i
      · subst l
        simpa only [y,w,Pi.single_eq_same] using (expand_adele x).symm
      simp [y,e]
    rw [eq,map_sum,map_sum]
    exact Finset.sum_congr rfl fun r _ => (linF _ _).trans
      ((congrArg (w r * ·) (rat (Pi.single i ((b) r)))).trans (linG _ _).symm)
  have eq : z = ∑ i, Pi.single i (z i) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => step _ _

end
end ACSP.Arithmetic.Dihedral
