import ACSP.CompactIntegral
import ACSP.ScalarLift

/-!
# Testing a lifted vector on one coset

Suppose the reduction of an integral function on a compact group is
constant, and its characteristic-zero average vanishes. If the finite
quotients have odd order, the constant is zero in characteristic two.
The argument uses finite sums and needs no lift of a character.
-/
namespace ACSP.Wild.Average
open Topology Filter
noncomputable section
variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [CompactSpace N] [TotallyDisconnectedSpace N] {K R k : Type*}
    [Field K] [CommRing R] [Field k] (A : Average N K)

omit [IsTopologicalGroup N] [CompactSpace N] [TotallyDisconnectedSpace N] in
theorem constant (c : K) : A.integral (fun _ => c) = c := by
  have h : (fun _ : N => c) = c • (1 : N → K) := by ext; simp
  rw [h,map_smul,A.one,smul_eq_mul,mul_one]

theorem factors {f : N → K} (lc : IsLocallyConstant f) :
    ∃ H : OpenNormalSubgroup N, ∀ x y : N,
      QuotientGroup.mk' H.toOpenSubgroup.toSubgroup x =
      QuotientGroup.mk' H.toOpenSubgroup.toSubgroup y → f x = f y := by
  let b : functions N K := ⟨f,lc⟩
  have op := (Wild.smooth b).isOpen_fiber b
  obtain ⟨H,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op (by simp)
  refine ⟨H,fun x y eq => ?_⟩
  have h : x⁻¹ * y ∈ H.toOpenSubgroup.toSubgroup := QuotientGroup.eq.mp eq
  have a : action N K (x⁻¹ * y) b = b := sub h
  have e := congrArg (fun z : functions N K => z.val x) a
  rw [action_apply,mul_inv_cancel_left] at e
  exact e.symm

omit [IsTopologicalGroup N] [CompactSpace N] [TotallyDisconnectedSpace N] in
theorem sum_zero {Q : Type*} [Group Q] [Fintype Q]
    (p : N →* Q) (s : Q → N) (hs : ∀ a, p (s a) = a)
    {f : N → K} (lc : IsLocallyConstant f) (eq : ∀ x y, p x = p y → f x = f y)
    (zero : A.integral f = 0) : ∑ a, f (s a) = 0 := by
  let T (a : Q) (x : N) := f (x * s a)
  have h : (∑ a, T a) = fun _ => ∑ a, f (s a) := by
    funext x
    rw [Finset.sum_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft (p x)) _ _ fun a =>
      eq _ _ (by rw [map_mul,hs,hs]; rfl)
  have t (a : Q) : A.integral (T a) = 0 := (A.right f lc (s a)).trans zero
  rw [← A.constant (∑ a, f (s a)),← h,map_sum]
  simp [t]

theorem reduction (σ : R →+* k) (ι : R →+* K) (inj : Function.Injective ι)
    (orders : ∀ H : OpenNormalSubgroup N, (Nat.card (N ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (f : N → R) (lc : IsLocallyConstant (ι ∘ f)) (zero : A.integral (ι ∘ f) = 0)
    (c : k) (same : ∀ x, σ (f x) = c) : c = 0 := by
  obtain ⟨H,factor⟩ := factors lc
  let M := H.toOpenSubgroup.toSubgroup
  have : M.Normal := H.isNormal'
  have : Finite (N ⧸ M) := M.quotient_finite_of_isOpen H.toOpenSubgroup.isOpen
  let _ := Fintype.ofFinite (N ⧸ M)
  choose s hs using QuotientGroup.mk'_surjective M
  have vanish : ∑ a, f (s a) = 0 := by
    apply inj
    rw [map_sum,map_zero]
    exact A.sum_zero (QuotientGroup.mk' M) s hs lc factor zero
  have e := congrArg σ vanish
  rw [map_sum,map_zero] at e
  simp only [same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at e
  exact (mul_eq_zero.mp e).resolve_left (orders H)

end
end ACSP.Wild.Average
