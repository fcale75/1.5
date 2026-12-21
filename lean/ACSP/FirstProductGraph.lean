import ACSP.FirstBundleGraph

/-! # Recovering the action on the first factor from products -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
noncomputable section
variable {k X V W : Type} [Field k] [AddCommGroup X] (D : FirstBundle k X)
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (m : V →ₗ[k] D.Y →ₗ[k] W) (a : W →ₗ[k] W)

theorem change_of_products
    (total : ∀ y, ∃ t, ∀ z, a (m z y) = m z t)
    (vanish : ∀ x (y t : D.Y), (∀ z, a (m z y) = m z t) → (t.val x = 0 ↔ y.val (-x) = 0)) :
    ∃ (c : X → kˣ) (h : D.functions.RegularChange (pullFrame D.M Neg.neg) D.M c),
      ∀ z y, a (m z y) = m z (D.liftNegative h y) := by
  let R : Submodule k (D.Y × D.Y) :=
    { carrier := {b | ∀ z, a (m z b.1) = m z b.2}
      zero_mem' := fun z => by simp
      add_mem' := fun {b d} hb hd z => by
        simp only [Prod.fst_add,Prod.snd_add,map_add,hb z,hd z]
      smul_mem' := fun r b hb z => by
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,hb z] }
  obtain ⟨c,h,hc⟩ := D.change_of_graph R total vanish
  exact ⟨c,h,fun z y => hc y z⟩

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.FirstBundle
