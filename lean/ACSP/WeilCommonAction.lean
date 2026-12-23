import ACSP.PerfectCoverPair
import ACSP.WeilDoubleExtension

/-! A perfect cover acts uniquely on the Schrödinger space. On a
common perfect extension the two actions therefore coincide. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}
local notation "V" => Test k I P


theorem perfect_covariance {G : Type} [Group G] [Group.IsPerfect G]
    (p : G →* GroupSp I P) {ω ω' : G →* (V ≃ₗ[k] V)}
    (h : ∀ g v t, ω g * S lc v t = S lc (act (p g) v) t * ω g)
    (h' : ∀ g v t, ω' g * S lc v t = S lc (act (p g) v) t * ω' g)
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) (one : φ.val 0 = 1) : ω = ω' := by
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

end
end ACSP.Sp.Parameter

namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G]
set_option maxHeartbeats 1200000
variable {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc
variable {p : G →* GroupSp I P} {T : G →* (Test E I P ≃ₗ[E] Test E I P)}
variable {H : Type} [Group H] {q : H →* GroupSp I P}
    {U : H →* (Test E I P ≃ₗ[E] Test E I P)} {ε : G} {δ : H}

theorem WeilDouble.matching [Group.IsPerfect G] (d : WeilDouble lc p T ε)
    (e : WeilDouble lc q U δ) (nt : ∃ x, χ (.ofAdd x) ≠ 1) (one : φ.val 0 = 1)
    (g : G) : ∃ h : H, p g = q h ∧ T g = U h := by
  have central : q.ker ≤ Subgroup.center H := by
    intro h hh
    rcases (e.kernel h).mp hh with rfl|rfl
    · exact Subgroup.one_mem _
    exact e.central lc
  obtain ⟨L,inst,a,b,perf,sur,eq⟩ := Cover.common_perfect p q e.onto central
  have nz : ∃ x, reduce (algebraMap (R) E) χ (.ofAdd x) ≠ 1 := by
    obtain ⟨x,hx⟩ := nt
    exact ⟨x,fun r => hx (Units.ext (Subtype.ext (congrArg Units.val r)))⟩
  have same : T.comp a = U.comp b := by
    refine perfect_covariance (lc := ψ) (p.comp a) ?_ ?_ nz one
    · exact fun l v t => LinearEquiv.ext (d.covariance (a l) v t)
    intro l v t
    rw [MonoidHom.comp_apply p,eq]
    exact LinearEquiv.ext (e.covariance (b l) v t)
  obtain ⟨l,rfl⟩ := sur g
  exact ⟨b l,eq l,DFunLike.congr_fun same l⟩

end
end ACSP.Sp.Parameter
