import ACSP.NormalizedTransfer

/-!
# Degree-one classes at a prescribed compact level

Suppose powers of each element of the congruence quotient tend to
one through exponents invertible in k. Every invariant character of
the kernel extends uniquely across this quotient. This permits
descent at a prescribed prime without losing the original vector.
-/
namespace ACSP.Levels
open Kernel Filter Topology

variable {E A k : Type*} [Group E] [Group A] [Field k] [TopologicalSpace E]
    [IsTopologicalGroup E] [TopologicalSpace A] [IsTopologicalGroup A]
    {p : E →* A} {t : ℕ}

omit [IsTopologicalGroup E] in
theorem powers (f : V E k) (x : E) (n : ℕ) : f.val (x^n) = (n:k) * f.val x := by
  induction n with
  | zero => simp [at_one]
  | succ n ih => rw [pow_succ,f.property.1,ih,Nat.cast_succ,add_mul,one_mul]

omit [IsTopologicalGroup A] [IsTopologicalGroup E] in
theorem unique_at (op : IsOpenMap p) (tk : (t:k) ≠ 0)
    (lim : ∀ a : A, Tendsto (fun n : ℕ => a^(t^n)) atTop (𝓝 1))
    (f g : V E k) (eq : ∀ x : p.ker, f.val x.val = g.val x.val) : f = g := by
  let h : V E k := f - g
  have zero : h = 0 := by
    apply Subtype.ext
    funext x
    have near := op _ (h.property.2.isOpen_fiber 0)
    have one : 1 ∈ p '' {y | h.val y = 0} := ⟨1,at_one h,map_one _⟩
    obtain ⟨n,y,hy,e⟩ := ((lim (p x)).eventually (near.eventually_mem one)).exists
    let z : p.ker := ⟨x^(t^n) * y⁻¹,by
      rw [MonoidHom.mem_ker,map_mul,map_pow,map_inv,e,mul_inv_cancel]⟩
    have hz : h.val (x^(t^n) * y⁻¹) = 0 := sub_eq_zero.mpr (eq z)
    change h.val y = 0 at hy
    rw [h.property.1,at_inv,hy,neg_zero,add_zero,powers,Nat.cast_pow] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero n tk)
  exact sub_eq_zero.mp zero

variable [CompactSpace E] [TotallyDisconnectedSpace E] [CompactSpace A]
    [TotallyDisconnectedSpace A]

theorem extend_invariant (cont : Continuous p) (onto : Function.Surjective p)
    (op : IsOpenMap p) (tk : (t:k) ≠ 0)
    (lim : ∀ a : A, Tendsto (fun n : ℕ => a^(t^n)) atTop (𝓝 1))
    (f : V p.ker k) (inv : ∀ g : E, ∀ x y : p.ker, y.val = g*x.val*g⁻¹ → f.val y = f.val x) :
    ∃! F : V E k, ∀ x : p.ker, F.val x.val = f.val x := by
  obtain ⟨U,F,hF⟩ := extend op f
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    U.isOpen U.one_mem
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : Finite (A ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  let _ := Fintype.ofFinite (A ⧸ M)
  have : DiscreteTopology (A ⧸ M) := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
  let q := (QuotientGroup.mk' M).comp p
  have unit : (Fintype.card (A ⧸ M) : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    apply Frequency.order_unit
    intro b
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective M b
    obtain ⟨n,hn⟩ := ((lim a).eventually
      (N.toOpenSubgroup.isOpen.eventually_mem M.one_mem)).exists
    exact ⟨t^n,by rw [Nat.cast_pow]; exact pow_ne_zero _ tk,by
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hn⟩
  have le : q.ker ≤ pre p U := fun _ h =>
    sub ((QuotientGroup.eq_one_iff (N := M) (p _)).mp (MonoidHom.mem_ker.mp h))
  obtain ⟨T,hT⟩ := normalized_transfer (p := q) (QuotientGroup.continuous_mk.comp cont)
    ((QuotientGroup.mk'_surjective M).comp onto) unit (restrict le F)
  have agree (x : p.ker) : T.val x.val = f.val x := by
    refine hT _ (by rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp x.property,map_one]) _
      (fun g y ey => ?_)
    let z : p.ker := ⟨y.val,by
      rw [MonoidHom.mem_ker,ey,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp x.property,
        mul_one,mul_inv_cancel]⟩
    exact (congrArg (fun v : V p.ker k => v.val z) hF).trans (inv g x z ey)
  exact ⟨T,agree,fun T' h => unique_at op tk lim T' T (fun x => (h x).trans (agree x).symm)⟩

end ACSP.Levels
