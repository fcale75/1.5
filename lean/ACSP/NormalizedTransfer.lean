import ACSP.Levels
import ACSP.CompactGenerators

/-!
# Descent in degree one by normalized transfer

Choose a representative s(q) for each element of a finite quotient.
The correction s(q) x s(qp(x))⁻¹ belongs to the kernel. Summing
its character over q gives an additive map on the entire group.
On a subgroup where the character is conjugation invariant each
summand agrees with the original character.
-/
namespace ACSP.Levels
open Kernel Filter

variable {E Q k : Type*} [Group E] [Group Q] [Field k] [TopologicalSpace E]
    [IsTopologicalGroup E] [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {p : E →* Q}

theorem normalized_transfer (cont : Continuous p) (onto : Function.Surjective p)
    (unit : (Fintype.card Q : k) ≠ 0) (f : V p.ker k) :
    ∃ F : V E k, ∀ x : E, p x = 1 → ∀ c : k,
      (∀ g : E, ∀ y : p.ker, y.val = g*x*g⁻¹ → f.val y = c) → F.val x = c := by
  choose s hs using onto
  let a : Q → E → p.ker := fun q x => ⟨s q * x * (s (q * p x))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,hs,hs,mul_inv_cancel]⟩
  have mul (q : Q) (x y : E) : a q (x*y) = a q x * a (q*p x) y := by
    apply Subtype.ext
    change s q * (x*y) * (s (q*p (x*y)))⁻¹ =
      s q * x * (s (q*p x))⁻¹ * (s (q*p x) * y * (s (q*p x*p y))⁻¹)
    rw [map_mul,← mul_assoc q]
    group
  have loc (q : Q) : IsLocallyConstant (fun x => f.val (a q x)) := by
    have cs : Continuous (fun r : Q => s (q*r)) := continuous_of_discreteTopology
    exact f.property.2.comp_continuous
      (((continuous_const.mul continuous_id).mul (cs.comp cont).inv).subtype_mk _)
  let T := fun x => (Fintype.card Q : k)⁻¹ * ∑ q, f.val (a q x)
  have add (x y) : T (x*y) = T x + T y := by
    have perm : ∑ q, f.val (a (q*p x) y) = ∑ q, f.val (a q y) :=
      Fintype.sum_equiv (Equiv.mulRight (p x)) _ _ (fun _ => rfl)
    unfold T
    simp only [mul,f.property.1,Finset.sum_add_distrib,perm,mul_add]
  have lc : IsLocallyConstant T := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [eventually_all.mpr (fun q => (IsLocallyConstant.iff_eventually_eq _).mp
      (loc q) x)] with y e
    exact congrArg (_ * ·) (Finset.sum_congr rfl (fun q _ => e q))
  refine ⟨⟨T,add,lc⟩,fun x hx c h => ?_⟩
  have e (q : Q) : f.val (a q x) = c := h (s q) (a q x) (by
    change s q * x * (s (q*p x))⁻¹ = _
    rw [hx,mul_one])
  change T x = _
  unfold T
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ unit]

end ACSP.Levels
