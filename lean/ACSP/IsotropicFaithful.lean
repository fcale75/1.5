import ACSP.IsotropicScaling

/-! # Faithfulness of lifts supported on a totally isotropic pair -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

local notation "V" => Vec I K
local notation "E" => axis i K
local notation "F" => dualAxis i K

local notation "L" => liftV i c
local notation "B" => Submodule K (Vec I K)

theorem liftV_pow (v : V) (a : K) (n : ℕ) : L v a ^ n = L v (n*a) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul,liftV_trivial]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,liftV_add]

theorem liftV_fixed {g : M} {v : V} (fix : act (proj g) v = v) (a : K) :
    Commute g (L v a) := by
  apply mul_inv_eq_iff_eq_mul.mp
  rw [liftV_conj,fix]

theorem scale_power {v w : V} (orth : form v w = 0)
    {g : M} (hg : g ∈ directions i c (pairSpace v w))
    (one : proj g = 1) (n : ℕ) (hn : n ≠ 0) : g = g ^ (n^2) := by
  obtain ⟨d,hd⟩ := scale_span orth (Nat.cast_ne_zero (R := K) |>.mpr hn)
  let q := section₀ c d
  have eq : q*g*q⁻¹ = g ^ (n^2) := by
    refine dir_induction i c hg (P := fun y => q*y*q⁻¹ = y ^ (n^2)) ?_ ?_
    · rw [mul_one,mul_inv_cancel,one_pow]
    intro z hz a y hy h
    have comm := liftV_fixed i c (dir_fix i c hy (fun _ hu => orth_pair orth hu hz)) a
    rw [← conj_mul,liftV_conj,show proj q = d from rfl,hd z hz,liftV_smul,h,
      comm.symm.mul_pow,liftV_pow,Nat.cast_pow]
  have cen := Subgroup.mem_center_iff.mp (central c (MonoidHom.mem_ker.mpr one)) q
  rwa [cen,mul_inv_cancel_right] at eq

theorem isotropic_faithful {v w : V} (orth : form v w = 0)
    {g : M} (hg : g ∈ directions i c (pairSpace v w)) (one : proj g = 1) : g = 1 := by
  have h : g = g^4 := scale_power i c orth hg one 2 (by decide)
  have f : g = g^9 := scale_power i c orth hg one 3 (by decide)
  have three : g^3 = 1 := mul_right_cancel (b := g) (by rw [one_mul,← pow_succ]; exact h.symm)
  rw [f,show (9:ℕ) = 3*3 by decide,pow_mul,three,one_pow]

theorem isotropic_eq {v w : V} (orth : form v w = 0)
    {g l : M} (hg : g ∈ directions i c (pairSpace v w))
    (hl : l ∈ directions i c (pairSpace v w)) (e : proj g = proj l) : g = l := by
  apply mul_inv_eq_one.mp
  exact isotropic_faithful i c orth ((directions i c _).mul_mem hg
    ((directions i c _).inv_mem hl)) (by rw [map_mul,map_inv,e,mul_inv_cancel])

end RankOne

end
end ACSP.Sp

