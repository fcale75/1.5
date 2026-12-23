import ACSP.HurwitzResidueCocycle
import ACSP.HurwitzRankConsequences
import ACSP.HurwitzOddTransfer

/-! # Transfer for the two-generator rank test

Compare a cocycle pulled back by the correspondence and by inclusion.
Their difference has zero evaluation at the origin. Transfer this
difference to the full group, where the rank computation applies. -/
namespace ACSP.Hurwitz.Hecke
open Words FiniteModel ACSP.Hurwitz.Arithmetic.ResiduePencil groupCohomology
noncomputable section
variable {k : Type} [Field k] {V : Rep.{0} k H} {U : Subgroup H}
set_option maxHeartbeats 2500000

structure Reps (U : Subgroup H) where
  r : H ⧸ U → H
  rep : ∀ x, (r x : H ⧸ U) = x

namespace Reps
variable (s : Reps U)

def step (g : H) (x : H ⧸ U) : U :=
  ⟨(s.r (g • x))⁻¹ * (g * s.r x),QuotientGroup.eq.mp (by
    rw [s.rep]
    exact congrArg (fun t : H ⧸ U => g • t) (s.rep x).symm)⟩

theorem step_eq (g : H) (x : H ⧸ U) :
    s.r (g • x) * (s.step g x).val = g * s.r x := mul_inv_cancel_left _ _

theorem step_mul (g h : H) (x : H ⧸ U) :
    s.step (g*h) x = s.step g (h • x) * s.step h x := by
  apply Subtype.ext
  apply mul_left_cancel (a := s.r ((g*h) • x))
  rw [step_eq,mul_smul,Subgroup.coe_mul,← mul_assoc,step_eq,mul_assoc,mul_assoc,step_eq]

variable [Fintype (H ⧸ U)] (V)

def transfer (f : U → V) (g : H) : V :=
  ∑ x : H ⧸ U, V.ρ (s.r (g • x)) (f (s.step g x))

theorem transfer_cocycle (f : U → V)
    (hf : ∀ a b, f (a*b) = V.ρ a.val (f b) + f a) (g h : H) :
    s.transfer V f (g*h) = V.ρ g (s.transfer V f h) + s.transfer V f g := by
  have perm : (∑ x : H ⧸ U, V.ρ (s.r (g • (h • x))) (f (s.step g (h • x)))) =
      s.transfer V f g := Equiv.sum_comp (MulAction.toPerm h)
        (fun x : H ⧸ U => V.ρ (s.r (g • x)) (f (s.step g x)))
  rw [← perm,transfer,transfer,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_smul,step_mul,hf,map_add,← Module.End.mul_apply,← map_mul,step_eq,map_mul,
    Module.End.mul_apply]

variable {V}
theorem difference (φ : U →* H) (same : ∀ a : U, V.ρ (φ a) = V.ρ a.val)
    (e : V →ₗ[k] k) (test : Detected V e) (χ : H →* k)
    (scale : ∀ g v, e (V.ρ g v) = χ g * e v)
    (c : H → V) (hc : ∀ g h, c (g*h) = V.ρ g (c h) + c g)
    (ev : ∀ a : U, e (c (φ a)) = e (c a.val)) :
    ∃ v, ∀ g, s.transfer V (fun a => c (φ a) - c a.val) g = V.ρ g v - v := by
  let f (a : U) := c (φ a) - c a.val
  have eq (a b) : f (a*b) = V.ρ a.val (f b) + f a := by
    unfold f
    rw [map_mul,Subgroup.coe_mul,hc,hc,same,map_sub]
    abel
  have zero (g) : e (s.transfer V f g) = 0 := by
    rw [transfer,map_sum]
    exact Finset.sum_eq_zero (fun x _ => by rw [scale];unfold f;rw [map_sub,ev,sub_self,mul_zero])
  exact test _ (s.transfer_cocycle V f eq) ((zero B).trans (zero A).symm)


theorem degree {N : Subgroup H} (inside : ∀ x, s.r x ∈ N)
    (triv : ∀ n ∈ N, ∀ v : V, V.ρ n v = v)
    (φ : U →* H) (same : ∀ a : U, V.ρ (φ a) = V.ρ a.val)
    (e : V →ₗ[k] k) (test : Detected V e) (χ : H →* k)
    (scale : ∀ g v, e (V.ρ g v) = χ g * e v)
    (c : H → V) (hc : ∀ g h, c (g*h) = V.ρ g (c h) + c g)
    (ev : ∀ a : U, e (c (φ a)) = e (c a.val)) (n : N) :
    (∑ x : H ⧸ U, c (φ (s.step n x))) = Fintype.card (H ⧸ U) • c n.val := by
  obtain ⟨v,hv⟩ := s.difference φ same e test χ scale c hc ev
  have d := hv n.val
  rw [triv _ n.property,sub_self,transfer] at d
  simp only [triv _ (inside _),Finset.sum_sub_distrib,sub_eq_zero] at d
  have t (x : H ⧸ U) :
      c (s.step n x).val = c n.val + c (s.r x) - c (s.r (n.val • x)) := by
    have eq := congrArg c (s.step_eq n.val x)
    rw [hc,hc,triv _ (inside _),triv _ n.property] at eq
    rw [eq_sub_iff_add_eq,eq,add_comm]
  rw [d]
  simp only [t,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ]
  rw [show (∑ x : H ⧸ U, c (s.r (n.val • x))) = ∑ x : H ⧸ U, c (s.r x) from
    Equiv.sum_comp (MulAction.toPerm n.val) (fun x => c (s.r x)),add_sub_cancel_right]

end Reps
end
end ACSP.Hurwitz.Hecke
