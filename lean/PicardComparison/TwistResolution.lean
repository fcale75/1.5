import TwistMonomials

/-! # Serre vanishing for the diagrams of sections on intersections -/
namespace ACSP.Polarization.Finiteness.Diagram
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {k V W : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ι : Type} [DecidableEq ι]
    {M : Finset ι → Submodule k V} {N : Finset ι → Submodule k W}

theorem shift_zero (mono : Monotone M) (f : V →ₗ[k] W)
    (sur : ∀ J, J.Nonempty → (M J).map f = N J) (n : ℕ)
    (free : cycles M n ≤ boundaries M n)
    (rel : cycles (fiber M f) (n+1) ≤ boundaries (fiber M f) (n+1)) :
    cycles N n ≤ boundaries N n := by
  intro y hy
  have ly := hy.1
  rw [← cochain_map M N f sur] at ly
  obtain ⟨x,hx,rfl⟩ := ly
  have h : diff (k := k) x ∈ cycles (fiber M f) (n+1) := by
    refine ⟨?_,square x⟩
    rw [fiber_cochains]
    refine ⟨diff_mem mono hx,show act f (diff (k := k) x) = 0 from ?_⟩
    rw [← commute]
    exact hy.2
  obtain ⟨z,hz,dz⟩ := rel h
  rw [fiber_cochains] at hz
  have e : x - z ∈ cycles M n :=
    ⟨Submodule.sub_mem _ hx hz.1,show diff (k := k) (x-z) = 0 by rw [map_sub,dz,sub_self]⟩
  obtain ⟨w,hw,dw⟩ := free e
  refine ⟨act f w,?_,?_⟩
  · rw [← cochain_map M N f sur]
    exact ⟨_,hw,rfl⟩
  · rw [commute,dw,map_sub,show act f z = 0 from hz.2,sub_zero]

variable [Fintype ι]

theorem Action.Coherent.high_twist {t : Action ι k V} (h : t.Coherent M) (o : ι)
    (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, ∀ m ≥ a, cycles (t.twist M o m) n ≤ boundaries (t.twist M o m) n := by
  suffices aux : ∀ d n : ℕ, 0 < n → Fintype.card ι ≤ n+d →
      ∀ {U : Type} [AddCommGroup U] [Module k U] (N : Finset ι → Submodule k U)
      (u : Action ι k U), u.Coherent N →
      ∃ a : ℕ, ∀ m ≥ a, cycles (u.twist N o m) n ≤ boundaries (u.twist N o m) n by
    exact aux (Fintype.card ι) n hn (by omega) M t h
  intro d
  induction d with
  | zero =>
    intro n _ le U ug um N u _
    refine ⟨0,fun m _ x hx => ?_⟩
    have e : x = 0 := by
      funext J
      by_contra a
      have q := (hx.1.2 J a).2
      have := Finset.card_le_univ J
      omega
    rw [e]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro n pos le U ug um N u c
    obtain ⟨B,bf,b,w,mem,gen⟩ := Twist.generators u c
    obtain ⟨r,_,ext⟩ := Twist.common_power u b w c mem
    have a := Twist.coherent (k := k) (G := B) (r := r) o
    have e := Twist.equivariant u b w (r := r) o
    have s := a.surject c e (Twist.evaluation_onto u b w c ext gen)
    obtain ⟨j,hj⟩ := ih (n+1) (by omega) (by omega) _ _ (a.fiber_coherent e)
    refine ⟨max j r,fun m hm => ?_⟩
    apply shift_zero (Action.twist_mono a o m) _ (Action.twist_surj e a.stable c.stable s o m)
      n (Twist.free_high o (le_of_max_le_right hm) pos)
    rw [Action.twist_kernel e a.stable]
    exact hj m (le_of_max_le_left hm)

end
end ACSP.Polarization.Finiteness.Diagram
#print axioms ACSP.Polarization.Finiteness.Diagram.Action.Coherent.high_twist
