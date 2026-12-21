import ACSP.TateTorus

/-! # Descent of the integral torus action to the residue field -/
namespace ACSP.Arithmetic.Dihedral.Tate
open Sp RankOne
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I]
    {b : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)} (T : Isogeny b) {i : I}
    {A : Type} [Group A] [TopologicalSpace A]
    {ι : Group₂ ℚ_[p] →* A} {P Q : OpenSubgroup A}
    (γ : Q.toSubgroup →* Vec I (ZMod p) ≃ₗ[ZMod p] Vec I (ZMod p))

def Isogeny.Conjugates (ι : Group₂ ℚ_[p] →* A) (i : I) : Prop :=
  ∀ (q : Q.toSubgroup) (u : ℤ_[p]ˣ),
    q.val = ι (Matrix.SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (torus u)) →
    ∀ x y, T.B y = scale i u (T.B x) → γ q (red x) = red y

theorem unit_product (u v : ℤ_[p]ˣ) : reduceUnit (u*v) = reduceUnit u * reduceUnit v := by
  apply Units.ext
  exact map_mul PadicInt.toZMod u.val v.val

theorem torus_product (u v : ℤ_[p]ˣ) : torus (u*v) = torus u * torus v := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [torus,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

variable [Fintype I]

theorem Isogeny.descend (h : Aligned b i) (std : Level ι i ⊤ P)
    (image : Level ι i T.B.range Q) (action : T.Conjugates γ ι i) :
    ∃ α : (ZMod p)ˣ →* Vec I (ZMod p) ≃ₗ[ZMod p] Vec I (ZMod p),
      (∀ u m, γ ((T.commonTorus h std image).second (torus u)) m = α (reduceUnit u) m) ∧
      (∀ a m, b (α a m) = scalePair i a (b m)) := by
  let D := T.commonTorus h std image
  let f := fun (u : ℤ_[p]ˣ) => γ (D.second (torus u))
  have act (u : ℤ_[p]ˣ) (x y) (e : T.B y = scale i u (T.B x)) :
      f u (red x) = red y :=
    action _ u (T.diagonal h std image u) x y e
  have same (u v : ℤ_[p]ˣ) (e : reduceUnit u = reduceUnit v) : f u = f v := by
    ext m
    obtain ⟨x,rfl⟩ := onto m
    obtain ⟨y,ey⟩ := T.stable h u x
    obtain ⟨z,ez⟩ := T.stable h v x
    rw [act u x y ey,act v x z ez,T.factor h e x ey ez]
  choose l hl using (lift_unit (p := p))
  have mul (a c : (ZMod p)ˣ) : f (l (a*c)) = f (l a) * f (l c) := by
    rw [same (l (a*c)) (l a*l c) (by rw [unit_product,hl,hl,hl])]
    unfold f
    rw [torus_product,map_mul,map_mul]
  refine ⟨MonoidHom.mk' (fun a => f (l a)) mul,?_,?_⟩
  · intro u m
    exact DFunLike.congr_fun (same u (l (reduceUnit u)) (hl _).symm) m
  intro a m
  obtain ⟨x,rfl⟩ := onto m
  obtain ⟨y,ey⟩ := T.stable h (l a) x
  change b (f (l a) (red x)) = _
  rw [act _ _ _ ey,← T.reduce,ey,red_scale,hl,T.reduce]

end
end ACSP.Arithmetic.Dihedral.Tate
