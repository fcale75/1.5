import ACSP.PrincipalSchur
import ACSP.SpectralSupport

/-! # Nonzero localization determines the scalar on a simple admissible representation -/
namespace ACSP.Picard
noncomputable section
variable {k Z V : Type} [Field k] [CommRing Z] [Algebra k Z] [AddCommGroup V] [Module k V]

def inSupport (A : Z →+* Module.End k V) (ev : Z →ₐ[k] k) : Prop :=
  let _ : Module Z V := Module.compHom V A
  Nontrivial (LocalizationAt ev.toRingHom V)

theorem scalar_of_support (A : Z →+* Module.End k V) (ev : Z →ₐ[k] k)
    (const : ∀ c v, A (algebraMap k Z c) v = c • v)
    (live : inSupport A ev) (z : Z) (a : k) (eq : ∀ v, A z v = a • v) :
    a = ev z := by
  let _ : Module Z V := Module.compHom V A
  by_contra ne
  let b := z - algebraMap k Z a
  have nb : ev b ≠ 0 := by
    unfold b
    rw [map_sub,AlgHom.commutes]
    exact sub_ne_zero.mpr (Ne.symm ne)
  let u : denominators ev.toRingHom := ⟨b,nb⟩
  have zero (v : V) : u • v = 0 := by
    change A (z - algebraMap k Z a) v = 0
    rw [map_sub,LinearMap.sub_apply,eq,const,sub_self]
  have vanish (x : LocalizationAt ev.toRingHom V) : x = 0 := by
    induction x using LocalizedModule.induction_on with
    | _ v s =>
      rw [← LocalizedModule.zero_mk s]
      exact LocalizedModule.mk_eq.mpr ⟨u,by rw [smul_zero,smul_zero,smul_comm u s,zero,smul_zero]⟩
  obtain ⟨x,y,h⟩ := (show Nontrivial (LocalizationAt ev.toRingHom V) from live).exists_pair_ne
  exact h ((vanish x).trans (vanish y).symm)

end
end ACSP.Picard
