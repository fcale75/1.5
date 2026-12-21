import ACSP.InversionOrigin

/-! # The invariant frame gives the evaluation on the Čech complex -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M : X.Modules} {U : X.Opens}
    {α : L ⟶ (Scheme.Modules.pushforward s).obj L}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {inv : s ≫ s = 𝟙 X}

theorem region_singleton (D : Atlas X s o) : region D {o} = D.U o := by
  apply le_antisymm (singleton_le D)
  refine le_iInf fun i => ?_
  rw [Finset.mem_singleton.mp i.property]

theorem generator_restrict {V : X.Opens} (le : V ≤ U) (eq : V = U)
    {τ : Γ(M,U)} (basis : TensorFrame.Generator Γ(X,U) τ) :
    Function.Bijective (fun a : Γ(X,U) =>
      X.presheaf.map (homOfLE le).op a • M.presheaf.map (homOfLE le).op τ) := by
  subst V
  have h : homOfLE le = 𝟙 U := rfl
  rw [h,show (𝟙 U).op = 𝟙 (Opposite.op U) from rfl,X.presheaf.map_id,M.presheaf.map_id]
  exact basis

variable (e : Spec (CommRingCat.of k) ⟶ X)
    (rat : e ≫ p = 𝟙 _) (fix : e ≫ s = e)
    (over : s ≫ p = p) (lin : Linearized α inv)
    (T : LocalSquare α η U) (D : Atlas X s (origin e))
    (eq : D.U (origin e) = U)

include rat fix lin T in
/-- Use the product of the basis section with its image, so the
coefficient of the action on the new basis is one. -/
theorem fixed_chart :
    ∃ C : SquareChart η D over, C.τ = restrict p M ((singleton_le D).trans eq.le) (normFrame T) ∧
      C.u = 1 ∧ C.point ≫ (D.affine (origin e)).fromSpec = e := by
  subst U
  obtain ⟨z,hz⟩ := affine_origin e (D.affine (origin e)) ((D.unique _).mpr rfl)
  have basis := normFrame_spec T over lin
  let τ := restrict p M (singleton_le D) (normFrame T)
  have fixed : actOn η over (region_stable D {origin e}) τ = τ := by
    unfold τ
    rw [actOn_res η over T.stable,show actOn η over T.stable (normFrame T) = _ from basis.2]
  refine ⟨{ point := z
            rat := by rw [hz,rat]
            fixed := by rw [hz,fix]
            τ := τ
            basis := generator_restrict (singleton_le D) (region_singleton D) basis.1
            u := 1
            norm := by rw [map_one,mul_one]
            square := ?_ },rfl,rfl,hz⟩
  rw [fixed,scale,one_pow,map_one,one_smul]

end
end ACSP.Inversion.ProjectivePair.Cech
