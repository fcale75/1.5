import ACSP.CofinalPullComparison

/-! # Localization is detected on any cofinal sequence of principal levels -/
namespace ACSP.Picard.Sim.Ball
open Filter CosetInduction LocalInertia Weil Generation ClassSet
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A B : LocalLevel t I → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : LocalTower t I k A} {T : LocalTower t I k B} {m : ℕ}
    (f : CofinalComparison m S.restriction T.restriction) (C : ParabolicCenter t I k)
attribute [local instance] ParabolicCenter.ringZ

include f in
theorem CofinalComparison.zeroAt (r : weil t →* Torus k I) (v : T.zeroAt C r) :
    S.zeroAt C r := by
  let _ := Module.compHom S.Limit (C.center.act S.rep S.smooth)
  let _ := Module.compHom T.Limit (C.center.act T.rep T.smooth)
  let l := T.toFull.comp f.lift
  have eq (g : GroupAt ℚ_[t] I) (x : S.restriction.Limit) :
      l (S.restriction.rep g x) = T.rep g (l x) := by
    rw [LinearMap.comp_apply,f.intertwine,T.intertwine]
    rfl
  apply (localization_zero_iff (denominators (C.eval (Sim.diag.comp r))) S.Limit).mpr
  intro x
  obtain ⟨y,rfl⟩ := S.surjective x
  obtain ⟨z,hz⟩ := (localization_zero_iff (denominators (C.eval (Sim.diag.comp r))) T.Limit).mp v (l y)
  refine ⟨z,?_⟩
  have kill : C.center.act S.restriction.rep S.restriction.smooth z.val y = 0 := by
    apply T.injective.comp f.injective
    change l _ = l 0
    rw [C.center.natural _ _ S.restriction.smooth T.smooth l eq,map_zero]
    exact hz
  change C.center.act S.rep S.smooth z.val (S.toFull y) = 0
  rw [← C.center.natural _ _ S.restriction.smooth S.smooth S.toFull S.intertwine,kill,map_zero]

include f in
theorem CofinalComparison.genericZero (v : T.genericZero C) : S.genericZero C := by
  intro χ h sem fin ram
  exact f.zeroAt C _ (v χ h sem fin ram)

end
end ACSP.Picard.Sim.Ball
