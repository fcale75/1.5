import ACSP.CechClassShift

/-! # The injection in degree one via the connecting homomorphism -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o) (S : ShortComplex X.Modules)

variable [CharP k 2] [Mono S.f] [TopCat.Presheaf.IsFlasque S.X₂.presheaf]

theorem first_class_inj (ex : S.Exact) {T : Type 1} (δ : Γ(S.X₃,⊤) → T)
    (lift : ∀ x y, δ x = δ y → ∃ z, S.g.app ⊤ z = x - y) :
    Nonempty (positiveCech p S.X₁ D 0 ↪ T) := by
  choose c hc using fun x : positiveCech p S.X₁ D 0 =>
    Submodule.Quotient.mk_surjective (boundaryMap p S.X₁ D 0).range x
  choose b hb closed using fun x => terms_primitive p D S (LinearMap.mem_ker.mp (c x).property)
  choose v hv using fun x => glue p S.X₃ D _ (closed x)
  refine ⟨fun x => δ (v x),?_⟩
  intro x y eq
  obtain ⟨a,ha⟩ := lift _ _ eq
  refine (hc x).symm.trans (Eq.trans ?_ (hc y))
  apply (class_eq p D).mpr
  refine terms_complete p D S ex (b := b x - b y) ?_ (global_closed p D S.X₂ a) ?_
  · rw [map_sub,hb,hb,map_sub]
  rw [map_sub]
  funext J
  refine (onSections_restrict p S.g le_top a).trans ?_
  change restrict p S.X₃ (show region D J.val ≤ ⊤ from le_top) (S.g.app ⊤ a) = _
  rw [ha,map_sub,hv,hv]
  rfl


end
end ACSP.Inversion.ProjectivePair.Cech

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
open CategoryTheory.Abelian Limits
variable {Y : Scheme.{0}}
section
variable {A : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})}
    [HasExt.{1} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})]

theorem first_boundary (h : A.ShortExact) :
    ∃ δ : A.X₃.obj.obj (.op ⊤) → Sheaf.H.{1} A.X₁ 1,
      ∀ x y, δ x = δ y → ∃ z, A.g.hom.app (.op ⊤) z = x - y := by
  let e := Sheaf.H.equiv₀.{1} A.X₃ isTerminalTop
  let δ := Sheaf.H.δ.{1} h 0 1 rfl
  refine ⟨fun x => δ (e.symm x),fun x y eq => ?_⟩
  apply Sheaf.H.longSequence_equiv₀_exact₃.{1} h isTerminalTop
  change δ (e.symm (x-y)) = 0
  change δ (e.symm x) = δ (e.symm y) at eq
  rw [map_sub,map_sub,eq,sub_self]

theorem positive_boundary (h : A.ShortExact) (n : ℕ)
    (zero : Subsingleton (Sheaf.H.{1} A.X₂ (n+1))) :
    Nonempty (Sheaf.H.{1} A.X₃ (n+1) ↪ Sheaf.H.{1} A.X₁ (n+2)) := by
  let δ := Sheaf.H.δ.{1} h (n+1) (n+2) rfl
  have inj : Function.Injective δ := by
    intro x y eq
    have hx : δ (x-y) = 0 := by rw [map_sub,eq,sub_self]
    obtain ⟨z,hz⟩ := Sheaf.H.longSequence_exact₃.{1} h (x-y) rfl hx
    apply sub_eq_zero.mp
    rw [← hz,zero.elim z 0,map_zero]
  exact ⟨fun x => δ x,inj⟩

end

variable {S : ShortComplex Y.Modules} (ex : S.ShortExact)

include ex in
theorem first_connecting :
    ∃ δ : Γ(S.X₃,⊤) → sheafCohomology S.X₁ 1,
      ∀ x y, δ x = δ y → ∃ z, S.g.app ⊤ z = x - y := by
  let _ := HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
  exact first_boundary (Y := Y) (additive_exact ex)

include ex in
theorem higher_connecting [TopCat.Presheaf.IsFlasque S.X₂.presheaf] (n : ℕ) :
    Nonempty (sheafCohomology S.X₃ (n+1) ↪ sheafCohomology S.X₁ (n+2)) := by
  let _ := HasExt.standard (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
  let _ := HasExt.standard (TopCat.Sheaf AddCommGrpCat.{0} Y)
  let A := S.map (additiveSheaf Y)
  have h : A.ShortExact := additive_exact ex
  have : TopCat.Sheaf.IsFlasque A.X₂ := ‹TopCat.Presheaf.IsFlasque S.X₂.presheaf›
  exact positive_boundary (Y := Y) h n ((wholeObject Y).acyclic A.X₂ n)

end
end ACSP.Inversion.ProjectivePair.Cech
