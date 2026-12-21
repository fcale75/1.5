import ACSP.PlaneAxes

/-! # The stabilizer of a vector centralizes its lifted transvections -/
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

theorem fix_axes {g : M} (e : act (proj g) E = E) (f : act (proj g) F = F) (t : K) :
    g * X i c t * g⁻¹ = X i c t := by
  have a (s : K) : proj g * x i s * (proj g)⁻¹ = x i s := by
    rw [axis_x,transv_conj,e]
  have b (s : K) : proj g * y i s * (proj g)⁻¹ = y i s := by
    rw [axis_y,transv_conj,f]
  have d (r : Kˣ) : proj g * w i r * (proj g)⁻¹ = w i r := by
    rw [w,← conj_mul,← conj_mul,a,b]
  rw [plane_comm,conjugate_commutatorElement]
  apply commutator_lifts (central c)
  · rw [map_mul,map_mul,map_inv,proj_t,h,← conj_mul,d,d]
  rw [map_mul,map_mul,map_inv,proj_x,a]

theorem orthogonal_commutes (z : V) (hz : form z E = 0) (a t : K) :
    Commute (section₀ c (transv z a)) (X i c t) := by
  rcases alternative_partner (z := z) (axis_ne (K := K) i) with ⟨r,rfl⟩|⟨v,nv,hv⟩
  · let s := -(r^2*a)
    have e : proj (section₀ c (transv (r • E) a)) = proj (X i c s) := by
      rw [projects,transv_smul,proj_x,axis_x,show -s = r^2*a from neg_neg _]
    apply mul_inv_eq_iff_eq_mul.mp
    rw [conj_eq c e,← x_add,add_comm,x_add,mul_inv_cancel_right]
  let b := (form v E)⁻¹ • v
  have hb : form b E = 1 := by unfold b; rw [form_smul,inv_mul_cancel₀ nv]
  have zb : form z b = 0 := by unfold b; rw [skew,form_smul,hv,mul_zero,neg_zero]
  obtain ⟨q,qe,qf⟩ := move_pair ((axis_pair i).trans hb.symm) (hb.trans_ne one_ne_zero)
  let Q := section₀ c q
  let g := section₀ c (transv z a)
  have p : proj (Q⁻¹ * g * Q) = q⁻¹ * transv z a * q := by
    rw [map_mul,map_mul,map_inv]; rfl
  have r : act (proj (Q⁻¹*g*Q)) E = E := by
    rw [p,act_mul,act_mul,qe,transv_fix _ hz,← qe,act_return,qe]
  have s : act (proj (Q⁻¹*g*Q)) F = F := by
    rw [p,act_mul,act_mul,qf,transv_fix _ zb,← qf,act_return]
  have comm := mul_inv_eq_iff_eq_mul.mp (fix_axes i c r s t)
  have l : Commute g (Q * X i c t * Q⁻¹) := by
    change g * (Q * X i c t * Q⁻¹) = Q * X i c t * Q⁻¹ * g
    calc
      _ = Q * (Q⁻¹*g*Q * X i c t) * Q⁻¹ := by group
      _ = _ := by rw [comm]; group
  have same : proj (Q * X i c t * Q⁻¹) = proj (X i c t) := by
    rw [map_mul,map_mul,map_inv,proj_x,show proj Q = q from rfl,axis_x,transv_conj,qe]
  apply commutatorElement_eq_one_iff_commute.mp
  rw [commutator_lifts (central c) (rfl : proj g = proj g) same.symm]
  exact commutatorElement_eq_one_iff_commute.mpr l

theorem fix_axis {g : M} (e : act (proj g) E = E) (t : K) :
    g * X i c t * g⁻¹ = X i c t := by
  let L := (Subgroup.centralizer {X i c t}).map proj
  have mem (z : V) (hz : form z E = 0) (a : K) : transv z a ∈ L := by
    refine ⟨section₀ c _,?_,projects c _⟩
    rw [SetLike.mem_coe,Subgroup.mem_centralizer_singleton_iff]
    exact (orthogonal_commutes i c z hz a t).eq
  have eq : form (act (proj g) F) E = form F E := by
    simpa only [e] using preserved (proj g) F E
  obtain ⟨_,⟨q,hq,rfl⟩,qe,qf⟩ := move_partner eq ((axis_pair i).trans_ne one_ne_zero) L mem
  have a := fix_axes i c (g := q*g) (by rw [map_mul,act_mul,e,qe])
    (by rw [map_mul,act_mul,qf]) t
  rw [SetLike.mem_coe,Subgroup.mem_centralizer_singleton_iff] at hq
  rw [conj_product] at a
  apply mul_left_cancel (a := q)
  apply mul_right_cancel (b := q⁻¹)
  rw [a,hq,mul_inv_cancel_right]

end RankOne

end
end ACSP.Sp

