import ACSP.WeilClopenPairs

/-! The trace decomposition of an even test function vanishing at
zero can be made without introducing any new nonzero values. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {O : Subring P} {φ : Test k I P}
local notation "V" => Test k I P

theorem trace_with_values (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) (f : V) (even : reflect f = f)
    (zero : f.val 0 = 0) :
    ∃ h : V, reflect h + h = f ∧ ∀ x, h.val x = f.val x ∨ h.val x = 0 := by
  classical
  have sep (x : I → P) (hx : x ∈ Function.support f.val) :
      ∃ U : Set (I → P), IsClopen U ∧ x ∈ U ∧ -x ∉ U := by
    have ne : x ≠ -x := by
      intro e
      have z : (2:P) • x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact e
      exact hx (((smul_eq_zero.mp z).resolve_left (by norm_num)) ▸ zero)
    obtain ⟨m,_,c,d,_,_⟩ := multipliers lc nt LinearMap.id (by intros; rfl) x (-x) ne
    exact ⟨_,c.isClopen_fiber (m x),rfl,Ne.symm d⟩
  obtain ⟨S,c,dis,cov⟩ := clopen_pairs f.property.2 sep
  let m := (LocallyConstant.const (I → P) (1:k)).indicator c
  let h := multiply f m m.isLocallyConstant
  have onS (x) (hx : x ∈ S) : h.val x = f.val x := by
    have e : m x = 1 := LocallyConstant.indicator_of_mem _ _ hx
    change m x * f.val x = _
    rw [e,one_mul]
  have off (x) (hx : x ∉ S) : h.val x = 0 := by
    have e : m x = 0 := LocallyConstant.indicator_of_notMem _ _ hx
    change m x * f.val x = _
    rw [e,zero_mul]
  have val (x) : h.val x = f.val x ∨ h.val x = 0 := by
    by_cases p : x ∈ S
    · exact Or.inl (onS x p)
    exact Or.inr (off x p)
  refine ⟨h,?_,val⟩
  apply Subtype.ext
  funext x
  have e : f.val (-x) = f.val x := by rw [← reflect_val,even]
  rw [Submodule.coe_add,Pi.add_apply,reflect_val]
  by_cases hx : x ∈ S
  · rw [onS x hx,off _ (dis x hx),zero_add]
  rw [off _ hx,add_zero]
  by_cases nx : f.val x = 0
  · exact (val (-x)).elim (fun p => p.trans e) (fun p => p.trans nx.symm)
  exact (onS _ ((cov x nx).resolve_left hx)).trans e

end
end ACSP.Sp.Parameter
