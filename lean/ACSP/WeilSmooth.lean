import ACSP.WeilSpherical

/-!
# Smoothness from a single integral ball

Integrality is open because the ball is a test function. Near a
fixed translation parameter the change of parameter is integral
and the scalar in the multiplication law is one.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [NontriviallyNormedField P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

open Filter Topology
variable {O : Subring P}

omit [Fintype I] [DecidableEq I] in
theorem Ball.near (ball : Ball O φ) (i : I) (a : P) (ha : a ∈ O) :
    ∀ᶠ b in 𝓝 a, b ∈ O := by
  have c : Continuous (fun b : P => fun _ : I => b) := continuous_pi fun _ => continuous_id
  filter_upwards [(φ.property.1.comp_continuous c).eventually_eq a] with b hb
  by_contra h
  have z := ball.2 (fun _ => b) (fun e => h (e i))
  exact zero_ne_one (z.symm.trans (hb.trans (ball.1 _ (fun _ => ha))))

variable [CharZero P]

theorem Ball.orbit (ball : Ball O φ) (i : I) (sd : SelfDual O ψ)
    (half : (2:P)⁻¹ ∈ O) (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))) :
    IsLocallyConstant (fun m => op lc m φ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro n
  have small : ∀ᶠ m : Vec I P in 𝓝 n, m - n ∈ lattice O := by
    apply eventually_all.mpr
    intro j
    have c : Continuous (fun m : Vec I P => m j - n j) := (continuous_apply j).sub continuous_const
    exact (c.tendsto n).eventually (ball.near i _ (by rw [sub_self]; exact O.zero_mem))
  have ct : Continuous (fun m : Vec I P => form (m-n) n / 2) :=
    ((continuous_id.sub continuous_const).dotProduct continuous_const).div_const _
  filter_upwards [small,(lc.comp_continuous ct).eventually_eq n] with m hm he
  have a : phase ψ n (m-n) = 1 := by
    change ψ (.ofAdd (form (m-n) n / 2)) = ψ (.ofAdd (form (n-n) n / 2)) at he
    simpa [phase,form] using he
  have e := Theta.proportional (law lc) (sd.fixed lc half ball) hm
  rw [a,Units.val_one,one_smul] at e
  exact e.symm

variable [CharP k 2]

theorem Covariant.smooth (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (i : I) (sd : SelfDual O ψ) (half : (2:P)⁻¹ ∈ O) (ball : Ball O φ) (f : Test k I P) :
    IsLocallyConstant (fun g => ω g f) := by
  have first : IsLocallyConstant (fun g => ω g φ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have c : Continuous (fun h => (g⁻¹ * h).val) :=
      continuous_subtype_val.comp (continuous_const.mul continuous_id)
    have small : ∀ᶠ h in 𝓝 g, ∀ a b, (g⁻¹ * h).val a b ∈ O := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      apply ((c.matrix_elem a b).tendsto g).eventually
      apply ball.near i
      rw [inv_mul_cancel]
      change (1 : Matrix (I ⊕ I) (I ⊕ I) P) a b ∈ O
      rw [Matrix.one_apply]
      split <;> simp
    filter_upwards [small] with h hh
    have eq := congrArg (ω g) (cov.spherical nt sd half ball _ hh)
    rwa [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left] at eq
  have cy := cyclic lc nt (show φ ≠ 0 from fun h => zero_ne_one (h ▸ ball.one))
  have mem : f ∈ Submodule.span k (Set.range fun m => op lc m φ) :=
    cy.symm ▸ Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m,rfl⟩ := hy
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have ct : Continuous (fun h : GroupSp I P => act h m) :=
      continuous_subtype_val.matrix_mulVec continuous_const
    have small : ∀ᶠ h in 𝓝 (1 : GroupSp I P), ω h (op lc m φ) = op lc m φ := by
      filter_upwards [first.eventually_eq 1,
        ((ball.orbit i sd half lc).comp_continuous ct).eventually_eq 1] with h e a
      change op lc (act h m) φ = op lc (act 1 m) φ at a
      rw [act_one] at a
      change ω h φ = ω 1 φ at e
      rw [map_one] at e
      unfold op
      rw [← LinearEquiv.mul_apply,cov,LinearEquiv.mul_apply,e]
      exact a
    have near : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
      have c : Continuous fun h => g⁻¹ * h := continuous_const.mul continuous_id
      simpa only [inv_mul_cancel] using c.tendsto g
    filter_upwards [near.eventually small] with h e
    have a := congrArg (ω g) e
    rwa [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left] at a
  | zero => simpa only [map_zero] using! (IsLocallyConstant.const (X := GroupSp I P) (0 : Test k I P))
  | add a b _ _ ha hb => simpa only [map_add] using! ha.add hb
  | smul a b _ hb => simpa only [map_smul] using! hb.comp (a • ·)

end
end ACSP.Sp.Parameter
