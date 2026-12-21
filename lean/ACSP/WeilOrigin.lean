import ACSP.ReflectionTrace

/-!
# Normalization on even functions

The operators commute with reflection. On even functions, evaluation
at zero kills the traces and identifies the quotient with the scalar
field. A perfect group acts trivially on this quotient.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

variable [CharP k 2] [CharZero P]

theorem Covariant.origin (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1) (even : ∀ x, φ.val (-x) = φ.val x)
    (g : GroupSp I P) (f : Test k I P) (hf : ∀ x, f.val (-x) = f.val x) :
    (ω g f).val 0 = f.val 0 := by
  have comm (a : GroupSp I P) (z : Test k I P) :
      ω negation (ω a z) = ω a (ω negation z) := by
    rw [← LinearEquiv.mul_apply,← map_mul,← negation_central,map_mul,LinearEquiv.mul_apply]
  have inv (z : Test k I P) : ω negation z = reflect z := by
    apply Subtype.ext
    funext x
    rw [cov.inversion nt one,reflect_val]
  have vanish (a : GroupSp I P) (z : Test k I P) (hz : ∀ x, z.val (-x) = z.val x)
      (zero : z.val 0 = 0) : (ω a z).val 0 = 0 := by
    obtain ⟨y,rfl⟩ := trace_zero lc nt z hz zero
    simp only [traceMap,LinearMap.add_apply,LinearMap.id_apply,← inv,map_add,← comm,
      Submodule.coe_add,Pi.add_apply,cov.inversion nt one,neg_zero,CharTwo.add_self_eq_zero]
  have scale (a : GroupSp I P) (z : Test k I P) (hz : ∀ x, z.val (-x) = z.val x) :
      (ω a z).val 0 = z.val 0 * (ω a φ).val 0 := by
    have h := vanish a (z - z.val 0 • φ) (fun x => by simp [hz,even]) (by simp [one])
    simpa [sub_eq_zero] using h
  have fixed : ω negation φ = φ := Subtype.ext (funext fun x =>
    (cov.inversion nt one φ x).trans (even x))
  let χ : GroupSp I P →* k := {
    toFun a := (ω a φ).val 0
    map_one' := by simp [one]
    map_mul' a b := by
      have h (x : I → P) : (ω b φ).val (-x) = (ω b φ).val x := by
        rw [← cov.inversion nt one,comm,fixed]
      rw [map_mul,LinearEquiv.mul_apply,scale a _ h,mul_comm] }
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  have trivial : χ.toHomUnits g = 1 :=
    Abelianization.commutator_subset_ker χ.toHomUnits Group.IsPerfect.mem_commutator
  have eq : (ω g φ).val 0 = 1 := congrArg Units.val trivial
  rw [scale g f hf,eq,mul_one]

end
end ACSP.Sp.Parameter
