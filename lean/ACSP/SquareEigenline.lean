import ACSP.Periodic
import ACSP.PrincipalBracket

/-! # A square preserves an eigenline in dimension at most two

If a nonscalar operator commutes with its conjugates, conjugation
permutes its eigenlines. There are at most two of them.
-/
namespace ACSP.OddDivision
open Module
noncomputable section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {A : V ≃ₗ[k] V} {v : V} {c : k}

theorem moved_eigenvector [CharZero k] [IsAlgClosed k] (ne : A ≠ 1)
    {n : ℕ} (pos : 0 < n) (per : A^n = 1) :
    ∃ (c : k) (v : V), v ≠ 0 ∧ A v = c • v ∧ A v ≠ v := by
  let T := A.toLinearMap
  let W := LinearMap.range (T - LinearMap.id)
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (by
    intro h
    apply ne
    apply LinearEquiv.ext
    intro x
    have mem : A x - x ∈ W := ⟨x,rfl⟩
    rw [h,Submodule.mem_bot,sub_eq_zero] at mem
    exact mem)
  have st : ∀ x ∈ W, T x ∈ W := by
    rintro _ ⟨y,rfl⟩
    exact ⟨T y,(map_sub T (T y) y).symm⟩
  let f : End k W := T.restrict st
  obtain ⟨c,hc⟩ := f.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  have nz : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  refine ⟨c,x.val,nz,congrArg Subtype.val hx.apply_eq_smul,?_⟩
  intro h
  obtain ⟨y,hy⟩ := x.property
  have p : Frequency.Periods T := by
    intro z
    refine ⟨n,Nat.cast_ne_zero.mpr pos.ne',?_⟩
    rw [Module.End.pow_apply]
    change (⇑A)^[n] z = z
    rw [← LinearEquiv.pow_apply,per]
    rfl
  exact nz (Frequency.no_block p (c := 1) (y := y) (by rw [one_smul]; exact h)
    (by rw [one_smul]; exact hy))

theorem pair_spans (dim : finrank k V ≤ 2) {w : V} (nv : v ≠ 0)
    (ind : ¬ ∃ t : k, t • v = w) (u : V) :
    ∃ a b : k, a • w + b • v = u := by
  have li : LinearIndependent k ![w,v] :=
    linearIndependent_fin2.mpr ⟨nv,fun a ha => ind ⟨a,ha⟩⟩
  have top := li.span_eq_top_of_card_eq_finrank (le_antisymm li.fintype_card_le_finrank
    (by simpa using dim))
  rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union] at top
  exact Submodule.mem_span_pair.mp (by rw [top]; exact Submodule.mem_top)

variable (dim : finrank k V ≤ 2) (nv : v ≠ 0) (ev : A v = c • v)
    (ns : ¬ ∀ x, A x = c • x)

include dim nv ev ns in
theorem eigenline_unique {w : V} (hw : A w = c • w) : ∃ t : k, t • v = w := by
  by_contra ind
  apply ns
  intro x
  obtain ⟨a,b,rfl⟩ := pair_spans dim nv ind x
  rw [map_add,map_smul,map_smul,hw,ev,smul_add,smul_comm c a,smul_comm c b]

include dim nv ev ns in
theorem commuting_line (B : V ≃ₗ[k] V) (h : Commute A B) :
    ∃ t : k, t • v = B v :=
  eigenline_unique dim nv ev ns (by rw [← LinearEquiv.mul_apply,h.eq,LinearEquiv.mul_apply,ev,map_smul])

include dim nv ev ns in
theorem conjugate_line (B : V ≃ₗ[k] V) (h : Commute A (B⁻¹*A*B)) :
    ∃ t : k, A (B v) = t • B v := by
  obtain ⟨t,ht⟩ := commuting_line dim nv ev ns _ h
  refine ⟨t,?_⟩
  have e := congrArg B ht
  rwa [map_smul,← LinearEquiv.mul_apply,← mul_assoc,← mul_assoc,mul_inv_cancel,
    one_mul,LinearEquiv.mul_apply,eq_comm] at e

include dim nv ev ns in
theorem square_line (B : V ≃ₗ[k] V) (h : Commute A (B⁻¹*A*B))
    (h' : Commute A (B*A*B⁻¹)) : ∃ t : k, t • v = (B^2) v := by
  by_cases hv : ∃ t : k, t • v = B v
  · obtain ⟨t,ht⟩ := hv
    exact ⟨t*t,by rw [sq,LinearEquiv.mul_apply,← ht,map_smul,← ht,mul_smul]⟩
  obtain ⟨a,ha⟩ := conjugate_line dim nv ev ns B h
  obtain ⟨b,hb⟩ := conjugate_line dim nv ev ns B⁻¹ (by rwa [inv_inv])
  have ne : b ≠ c := by
    rintro rfl
    obtain ⟨t,ht⟩ := eigenline_unique dim nv ev ns hb
    have nz : t ≠ 0 := by
      intro eq
      rw [eq,zero_smul,eq_comm,map_eq_zero_iff _ (B⁻¹).injective] at ht
      exact nv ht
    apply hv
    refine ⟨t⁻¹,?_⟩
    have e := congrArg B ht
    rw [map_smul,← LinearEquiv.mul_apply,mul_inv_cancel] at e
    change t • B v = v at e
    exact (congrArg (t⁻¹ • ·) e.symm).trans (inv_smul_smul₀ nz _)
  obtain ⟨u,w,hw⟩ := pair_spans dim nv hv (B⁻¹ v)
  have eq : (u*a-b*u) • B v + (w*c-b*w) • v = 0 := by
    rw [← hw,map_add,map_smul,map_smul,ha,ev,smul_add] at hb
    rw [sub_smul,sub_smul,mul_smul,mul_smul,mul_smul,mul_smul]
    rw [show ∀ p q r s : V, (p-q)+(r-s) = (p+r)-(q+s) by intros; abel,hb,sub_self]
  have li : LinearIndependent k ![B v,v] :=
    linearIndependent_fin2.mpr ⟨nv,fun t ht => hv ⟨t,ht⟩⟩
  have e := (LinearIndependent.pair_iff.mp li _ _ eq).2
  rw [mul_comm b,← mul_sub] at e
  rw [(mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne.symm),zero_smul,add_zero] at hw
  have nu : u ≠ 0 := by
    intro eq
    rw [eq,zero_smul,eq_comm,map_eq_zero_iff _ (B⁻¹).injective] at hw
    exact nv hw
  have z := congrArg B hw
  rw [map_smul,← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,mul_inv_cancel] at z
  refine ⟨u⁻¹,?_⟩
  rw [sq]
  exact (congrArg (u⁻¹ • ·) z.symm).trans (inv_smul_smul₀ nu _)

end
end ACSP.OddDivision
