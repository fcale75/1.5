import ACSP.ArithmeticFunctor
import ACSP.LatticeTheorem

/-!
# The congruence kernel is independent of the rational coordinates

A change of rational coordinates preserving the map to the adelic
group induces inverse continuous maps on the arithmetic completions.
They restrict to inverse maps on the congruence kernels.
-/
namespace ACSP.Arithmetic
open Topology Kernel
noncomputable section

variable {R S G : Type} [Group R] [Group S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (α : S ≃* R)

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem change_range : Set.range (ρ.comp α.toMonoidHom) = Set.range ρ := by
  ext g
  exact ⟨fun ⟨s,h⟩ => ⟨α s,h⟩,fun ⟨x,h⟩ => ⟨α.symm x,by simpa using h⟩⟩

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem change_dense (h : DenseRange ρ) : DenseRange (ρ.comp α.toMonoidHom) := by
  intro y
  rw [change_range]
  exact h y

include cp in
theorem change_completion :
    ∃ e : GroupOf (ρ.comp α.toMonoidHom) U ≃ₜ* GroupOf ρ U,
      ∀ x, p ρ U (e x) = p (ρ.comp α.toMonoidHom) U x := by
  let σ := ρ.comp α.toMonoidHom
  obtain ⟨f,cf,hf,h⟩ := completion_map σ U cp ρ U cp
    (i := α.toMonoidHom) (η := MonoidHom.id G) continuous_id (fun _ => rfl) (fun _ hx => hx)
  obtain ⟨g,cg,hg,_⟩ := completion_map ρ U cp σ U cp
    (i := α.symm.toMonoidHom) (η := MonoidHom.id G) continuous_id
    (by intro x; simp [σ]) (fun _ hx => hx)
  have l : Function.LeftInverse g f := by
    intro x
    refine (rational_dense σ (cosetAction σ U)).induction_on x
      (isClosed_eq (cg.comp cf) continuous_id) ?_
    intro s
    change g (f (j σ U s)) = j σ U s
    rw [hf,hg]
    simp
  have r : Function.RightInverse g f := by
    intro x
    refine (rational_dense ρ (cosetAction ρ U)).induction_on x
      (isClosed_eq (cf.comp cg) continuous_id) ?_
    intro t
    change f (g (j ρ U t)) = j ρ U t
    rw [hg,hf]
    simp
  exact ⟨{ toFun := f, invFun := g, left_inv := l, right_inv := r, map_mul' := map_mul f,
           continuous_toFun := cf, continuous_invFun := cg },h⟩

theorem change_kernel :
    Nonempty ((congruence (ρ.comp α.toMonoidHom) U cp).ker ≃ₜ* (congruence ρ U cp).ker) := by
  let σ := ρ.comp α.toMonoidHom
  obtain ⟨e,h⟩ := change_completion ρ U cp α
  have inv (x : GroupOf ρ U) : p σ U (e.symm x) = p ρ U x := by
    rw [← h,ContinuousMulEquiv.apply_symm_apply]
  let k : (p σ U).ker ≃ₜ* (p ρ U).ker :=
    { toFun x := ⟨e x.val, (h _).trans (MonoidHom.mem_ker.mp x.property)⟩
      invFun x := ⟨e.symm x.val,(inv _).trans (MonoidHom.mem_ker.mp x.property)⟩
      left_inv x := Subtype.ext (e.symm_apply_apply _)
      right_inv x := Subtype.ext (e.apply_symm_apply _)
      map_mul' x y := Subtype.ext (map_mul e x.val y.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨((kernelEquiv σ U cp).trans k).trans (kernelEquiv ρ U cp).symm⟩

end
end ACSP.Arithmetic
