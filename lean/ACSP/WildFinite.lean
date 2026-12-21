import ACSP.AutomorphicForms
import ACSP.OddRoot

/-! # A continuous two-dimensional 2-adic representation of wild inertia

At an odd place its restriction has finite image. On a stable lattice
it is enough to look at the trace and one diagonal entry modulo two.
The odd-order calculation first forces a scalar and then forces one.
-/
namespace ACSP.Hecke
open Matrix OddDivision Filter Topology
noncomputable section
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]

theorem smooth_of_near_one (f : G →* H) (h : ∀ᶠ g in 𝓝 (1 : G), f g = 1) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have t : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have h₁ : Continuous (fun y : G => x⁻¹ * y) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using h₁.tendsto x
  filter_upwards [t.eventually h] with y hy
  rw [map_mul,map_inv,inv_mul_eq_one] at hy
  exact hy.symm

local notation "K" => PadicAlgCl 2
local notation "O" => order (PadicAlgCl 2)
variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem wild_smooth (odd : ∀ N : OpenNormalSubgroup G, Odd N.toOpenSubgroup.toSubgroup.index)
    (ρ : G →* GL (Fin 2) K) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) :
    IsLocallyConstant ρ := by
  let M := integralModel ρ ct
  let k := AlgebraicClosure (ZMod 2)
  let π : O →+* k := (padic_reduction 2).choose
  have small (i : Fin 2) : ∀ᶠ g in 𝓝 (1:G), π ((M.τ g).val i i) = 1 := by
    have op := (open_multiples (two_ne_zero : (2:O) ≠ 0)).preimage
      ((M.cont i i).sub (continuous_const (y := (1:O))))
    have near : (1:G) ∈ {g | (2:O) ∣ (M.τ g).val i i - 1} := by simp
    filter_upwards [op.mem_nhds near] with g hg
    obtain ⟨x,hx⟩ := hg
    change (M.τ g).val i i - 1 = 2*x at hx
    apply sub_eq_zero.mp
    rw [← map_one π,← map_sub,hx,map_mul,map_ofNat,(CharTwo.two_eq_zero : (2:k) = 0),zero_mul]
  apply smooth_of_near_one
  filter_upwards [small 0,small 1] with g a b
  have decay : ‖(2:K)‖ < 1 := by simpa only [Nat.cast_ofNat] using padic_small 2
  have ord := Inertia.odd_order (fun n => open_multiples (pow_ne_zero n two_ne_zero))
    (separated decay) (Inertia.odd_powers_of_index odd) M.τ M.cont g
  have tr : π (M.τ g).val.trace = 0 := by
    rw [trace_fin_two,map_add,a,b,one_add_one_eq_two,(CharTwo.two_eq_zero : (2:k) = 0)]
  obtain ⟨d,hd⟩ := Inertia.scalar_of_odd_order π _ tr ord
  obtain ⟨n,hn,pow⟩ := ord
  have eq : d^n = 1 := by
    have e := congrArg (fun x : GL (Fin 2) O => x.val 0 0) pow
    simpa only [Units.val_pow_eq_pow_val,hd,smul_pow,one_pow,Matrix.smul_apply,
      one_apply_eq,smul_eq_mul,mul_one,Units.val_one] using e
  have nz : (n:k) ≠ 0 := by
    obtain ⟨m,rfl⟩ := hn
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero : (2:k) = 0),zero_mul,zero_add,Nat.cast_one]
    exact one_ne_zero
  rw [hd,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at a
  change g ∈ ρ.ker
  rw [← M.kernel,MonoidHom.mem_ker]
  exact Units.ext (by rw [hd,Balls.odd_root π nz eq a,one_smul,Units.val_one])

theorem wild_finite (odd : ∀ N : OpenNormalSubgroup G, Odd N.toOpenSubgroup.toSubgroup.index)
    (ρ : G →* GL (Fin 2) K) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) :
    Finite ρ.range := (wild_smooth odd ρ ct).range_finite.to_subtype

end
end ACSP.Hecke
