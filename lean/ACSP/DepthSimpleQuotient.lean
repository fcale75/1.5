import ACSP.DepthExact
import ACSP.WeilBall

/-! # A simple quotient seen by one Weil coordinate

Apply one plus reflection first. If that vanishes, use evaluation
at zero. If both vanish, the coordinate already lands in the core.
-/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
open Module
variable {k V Z : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup Z] [Module k Z]
    {ρ : GroupSp I P →* V ≃ₗ[k] V} {σ : GroupSp I P →* Z ≃ₗ[k] Z}
    {U : Submodule k V} {π : Pˣ}
open Filter Topology
variable [CharP k 2] [Group.IsPerfect (GroupSp I P)]
    [NeBot (𝓝[≠] (0 : I → P))] (M : Model P (I → P) σ)
    {T : V →ₗ[k] Z}

theorem select_quotient (st : Stable ρ U) (eq : Respects ρ σ U T)
    (nz : U.map T ≠ ⊥) (b : Z) (ev : σ M.J b = b) (one : M.val b 0 = 1) :
    (∃ l : V →ₗ[k] Z, Respects ρ σ U l ∧ U.map l = M.difference.range) ∨
    (∃ l : V →ₗ[k] k, Respects ρ 1 U l ∧ U.map l = ⊤) := by
  let d := M.difference.comp T
  have dh : Respects ρ σ U d := by
    intro g x hx
    simp only [d,LinearMap.comp_apply,eq g x hx,Model.difference,LinearMap.add_apply,
      LinearEquiv.coe_coe,LinearMap.id_apply,map_add,M.central_action]
  by_cases n : U.map d ≠ ⊥
  · exact Or.inl ⟨d,dh,le_antisymm (by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨T x,rfl⟩) (M.core_in _ n (Respects.stable st dh))⟩
  have even (x : V) (hx : x ∈ U) : σ M.J (T x) = T x := by
    have z : d x ∈ U.map d := ⟨x,hx,rfl⟩
    rw [not_ne_iff.mp n,Submodule.mem_bot] at z
    change σ M.J (T x) + T x = 0 at z
    have twice : T x + T x = 0 := by
      rw [← two_smul k,CharTwo.two_eq_zero,zero_smul]
    exact add_right_cancel (z.trans twice.symm)
  by_cases zero : ∀ x ∈ U, M.val (T x) 0 = 0
  · refine Or.inl ⟨T,eq,le_antisymm ?_ (M.core_in _ nz (Respects.stable st eq))⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (M.in_range _).mpr ⟨even x hx,zero x hx⟩
  push Not at zero
  obtain ⟨x,hx,ne⟩ := zero
  let l := (LinearMap.proj (0 : I → P)).comp (M.val.comp T)
  refine Or.inr ⟨l,?_,?_⟩
  · intro g y hy
    change M.val (T (ρ g y)) 0 = M.val (T y) 0
    rw [eq _ _ hy]
    exact M.eval_zero b ev one g _ (even _ hy)
  apply top_unique
  intro y _
  have n : l x ≠ 0 := ne
  exact ⟨(y/l x) • x,U.smul_mem _ hx,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ n]⟩

end
end ACSP.Sp.Parameter.Depth
