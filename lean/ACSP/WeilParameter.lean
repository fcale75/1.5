import ACSP.SchrodingerFull
import ACSP.ShearFixed

/-!
# Changing the additive character of the Weil representation

Conjugating by the similitude gives the required covariance. The
two actions then differ by scalars. Perfectness forces equality.
-/
namespace ACSP.Sp.Parameter
open Matrix
noncomputable section

variable {k P I : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ ψ' : Multiplicative P →* kˣ}

theorem eq_of_scalar {G Y : Type} [Group G] [Group.IsPerfect G] [AddCommGroup Y] [Module k Y]
    {ρ σ : G →* Y ≃ₗ[k] Y} (y : Y) (ny : y ≠ 0)
    (sc : ∀ g, ∃ a : k, ∀ z, ρ g z = a • σ g z) : ρ = σ := by
  choose a h using sc
  have cancel (g : G) (c d : k) (e : ρ g y = c • σ g y) (f : ρ g y = d • σ g y) : c = d :=
    smul_left_injective k (show σ g y ≠ 0 from (map_ne_zero_iff _ (σ g).injective).mpr ny)
      (e.symm.trans f)
  let χ : G →* k := {
    toFun := a
    map_one' := cancel 1 _ 1 (h _ _) (by simp)
    map_mul' g t := cancel (g*t) _ _ (h _ _) (by
      rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,h g,h t,map_smul,smul_smul]) }
  have trivial (g : G) : χ.toHomUnits g = 1 :=
    Abelianization.commutator_subset_ker χ.toHomUnits Group.IsPerfect.mem_commutator
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro x
  rw [h,show a g = 1 from congrArg Units.val (trivial g),one_smul]

def Covariant (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P) : Prop :=
  ∀ g v t, ω g * S lc v t = S lc (act g v) t * ω g

variable {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {lc' : IsLocallyConstant (fun a : P => ψ' (.ofAdd a))}
    {ω ω' : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}

theorem Covariant.rescale (h : Covariant lc ω) (c : Pˣ)
    (rel : ∀ a, ψ' (.ofAdd a) = ψ (.ofAdd (c.val*a))) :
    Covariant lc' (ω.comp (change c).toMonoidHom) := by
  intro g v t
  change ω (change c g) * _ = _ * ω (change c g)
  rw [scale_operator lc lc' c rel,scale_operator lc lc' c rel,h,change_act]

variable [CharZero P]

theorem Covariant.unique (h : Covariant lc ω) (h' : Covariant lc ω')
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) (φ : Test k I P) (one : φ.val 0 = 1) : ω = ω' := by
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  have nz : φ ≠ 0 := by
    intro e
    rw [e] at one
    exact zero_ne_one one
  apply eq_of_scalar φ nz
  intro g
  let T := (ω' g)⁻¹ * ω g
  have comm (v : Vec I P) (t : P) : T * S lc v t = S lc v t * T := by
    apply mul_left_cancel (a := ω' g)
    have e : ω' g * T = ω g := mul_inv_cancel_left _ _
    rw [← mul_assoc,e,h,← mul_assoc,h',mul_assoc,e]
  obtain ⟨a,ha⟩ := scalar lc nt T.toLinearMap
    (fun v t f => congrArg (fun A : Test k I P ≃ₗ[k] Test k I P => A f) (comm v t)) φ one
  refine ⟨a,fun f => ?_⟩
  have e := congrArg (ω' g) (ha f)
  rw [map_smul,LinearEquiv.coe_coe,← LinearEquiv.mul_apply,
    show ω' g * T = ω g from mul_inv_cancel_left _ _] at e
  exact e

theorem change_character (h : Covariant lc ω) (h' : Covariant lc' ω')
    (nt : ∃ t, ψ' (.ofAdd t) ≠ 1) (φ : Test k I P) (one : φ.val 0 = 1)
    (c : Pˣ) (rel : ∀ a, ψ' (.ofAdd a) = ψ (.ofAdd (c.val*a))) :
    ω' = ω.comp (change c).toMonoidHom :=
  h'.unique (h.rescale c rel) nt φ one

end
end ACSP.Sp.Parameter
