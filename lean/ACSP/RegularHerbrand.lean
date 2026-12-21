import ACSP.HerbrandTrivial
import ACSP.HerbrandPermutation

/-! # A regular orbit with arbitrary coefficients

On functions G → A the norm is constant with value the product of
the coordinates. A vector with product one is a difference.
-/
namespace ACSP.Herbrand
open Finset
open scoped Classical
noncomputable section
variable {G A : Type} [Group G] [Fintype G] [CommGroup A] {g : G}

def regNorm (G A : Type) [Group G] [Fintype G] [CommGroup A] : (G → A) →* (G → A) where
  toFun u := fun _ => ∏ x, u x
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [prod_mul_distrib]

def regDiff (A : Type) [CommGroup A] (g : G) : (G → A) →* (G → A) where
  toFun u := fun x => u x / u (g⁻¹ * x)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_div_mul_comm]

theorem cyclic_constant {B : Type} (gen : ∀ a, a ∈ Subgroup.zpowers g)
    (u : G → B) (fix : ∀ x, u (g⁻¹ * x) = u x) (a : G) : u a = u 1 := by
  obtain ⟨n,h⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (gen a⁻¹))
  have eq : g⁻¹ ^ n = a := by rw [inv_pow,h,inv_inv]
  rw [← eq]
  clear eq h
  induction n with
  | zero => rw [pow_zero]
  | succ n ih => rw [pow_succ',fix,ih]

theorem reg_zero (A : Type) [CommGroup A] (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    order (regNorm G A) (regDiff A g) = 1 := by
  apply Subgroup.relIndex_eq_one.mpr
  intro u hu
  have fix (a : G) : u (g⁻¹ * a) = u a := (div_eq_one.mp (congrFun (MonoidHom.mem_ker.mp hu) a)).symm
  refine ⟨Pi.mulSingle 1 (u 1),funext fun a => ?_⟩
  change (∏ x : G, Pi.mulSingle (1:G) (u 1) x) = u a
  simpa [Pi.mulSingle_apply] using (cyclic_constant gen u fix a).symm

theorem reg_one (A : Type) [CommGroup A] (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    order (regDiff A g) (regNorm G A) = 1 := by
  apply Subgroup.relIndex_eq_one.mpr
  intro u hu
  let f := QuotientGroup.mk' (regDiff A g).range
  let j := MonoidHom.mulSingle (fun _ : G => A)
  have same (a : A) (x : G) : f (j x a) = f (j 1 a) := by
    apply cyclic_constant gen (fun y => f (j y a)) _ x
    intro y
    have eq : regDiff A g (j (g⁻¹*y) a) = j (g⁻¹*y) a / j y a := by
      funext z
      change (Pi.mulSingle (g⁻¹*y) a : G → A) z / (Pi.mulSingle (g⁻¹*y) a : G → A) (g⁻¹*z) =
        (Pi.mulSingle (g⁻¹*y) a : G → A) z / (Pi.mulSingle y a : G → A) z
      simp [Pi.mulSingle_apply]
    have kill : f (regDiff A g (j (g⁻¹*y) a)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
    rwa [eq,map_div,div_eq_one] at kill
  have decomp : ∏ x, j x (u x) = u := by
    funext y
    change (∏ x, Pi.mulSingle x (u x)) y = u y
    simp [Finset.prod_apply,Pi.mulSingle_apply]
  have prod : ∏ x, u x = 1 := congrFun (MonoidHom.mem_ker.mp hu) 1
  apply (QuotientGroup.eq_one_iff _).mp
  change f u = 1
  conv_lhs => rw [← decomp,map_prod]
  rw [prod_congr rfl (fun x _ => same (u x) x),← map_prod,← map_prod,prod,map_one,map_one]

theorem regNorm_eq (u : G → A) : regNorm G A u = ∏ a : G, fun x => u (a⁻¹ * x) := by
  funext x
  rw [Finset.prod_apply]
  exact ((Equiv.inv G |>.trans (Equiv.mulRight x)).prod_comp u).symm

end
end ACSP.Herbrand
