import ACSP.ArithmeticFunctor

/-!
# Independence of the arithmetic completion from the compact open level

In the completion defined using W, the preimage of U is compact.
Therefore the rational map into that completion extends from the
completion defined using U. The reverse map is inverse by density.
-/
namespace ACSP.Arithmetic
open Topology Levels Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (ρ : R →* G)
    (U W : OpenSubgroup G) (cp : IsCompact (U : Set G)) (cw : IsCompact (W : Set G))
    (dense : DenseRange ρ)

include cp cw dense in
theorem level_map :
    ∃ f : GroupOf ρ U →* GroupOf ρ W, Continuous f ∧ ∀ x, f (j ρ U x) = j ρ W x :=
  extend_lattice ρ U cp (j ρ W) (pre (p ρ W) U)
    ((properties ρ W cw dense).2.2.isCompact_preimage cp) (fun x => x.property)

include cp cw dense in
theorem change_level :
    ∃ f : GroupOf ρ U ≃ₜ* GroupOf ρ W, (∀ x, f (j ρ U x) = j ρ W x) ∧
      ∀ y, p ρ W (f y) = p ρ U y := by
  obtain ⟨f,cf,hf⟩ := level_map ρ U W cp cw dense
  obtain ⟨g,cg,hg⟩ := level_map ρ W U cw cp dense
  have left : g ∘ f = id := (rational_dense ρ (cosetAction ρ U)).equalizer
    (cg.comp cf) continuous_id (funext fun x => (congrArg g (hf x)).trans (hg x))
  have right : f ∘ g = id := (rational_dense ρ (cosetAction ρ W)).equalizer
    (cf.comp cg) continuous_id (funext fun x => (congrArg f (hg x)).trans (hf x))
  have square : p ρ W ∘ f = p ρ U := (rational_dense ρ (cosetAction ρ U)).equalizer
    ((projection_continuous _ _).comp cf) (projection_continuous _ _)
    (funext fun x => congrArg (p ρ W) (hf x))
  exact ⟨{
    toFun := f, invFun := g, left_inv := congrFun left, right_inv := congrFun right,
    map_mul' := map_mul f, continuous_toFun := cf, continuous_invFun := cg },hf,congrFun square⟩

include cp cw dense in
theorem complete_at :
    ∃ f : pre (p ρ U) W →* Hat (lattice ρ W), Continuous f ∧
      ∀ x : lattice ρ W, f (atLevel (j ρ U) (pre (p ρ U) W) x) = inclusion _ x := by
  obtain ⟨f,hf,eq⟩ := change_level ρ U W cp cw dense
  let g := (f.toMulEquiv.toMonoidHom.comp (pre (p ρ U) W).subtype).codRestrict (level ρ W)
    (fun x => show p ρ W (f x.val) ∈ W from (eq _).symm ▸ (show p ρ U x.val ∈ W from x.property))
  have ct : Continuous g := (f.continuous.comp continuous_subtype_val).subtype_mk _
  let e := latticeEquiv ρ W cw
  refine ⟨e.symm.toMonoidHom.comp g,e.symm.continuous.comp ct,?_⟩
  intro x
  apply e.injective
  change e (e.symm (g _)) = _
  rw [ContinuousMulEquiv.apply_symm_apply,latticeEquiv_apply]
  exact Subtype.ext (hf _)

end
end ACSP.Arithmetic
