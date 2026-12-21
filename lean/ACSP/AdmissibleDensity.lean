import ACSP.AwayMultiplicity
import ACSP.SphericalFixed

/-! # Density on finite subsets of a smooth local constituent

The representation may be infinite dimensional. Schur's lemma uses
only one nonzero finite dimensional space of fixed vectors.
-/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

variable [IsAlgClosed K] [Nontrivial E]
    (irr : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    {U : Subgroup G} [FiniteDimensional K (fixedSpace τ U)]
    (witness : ∃ x ∈ fixedSpace τ U, x ≠ 0)

omit [Nontrivial E] in
include irr witness in
theorem local_schur (D : End K E) (comm : ∀ g x, τ g (D x) = D (τ g x)) :
    ∃ c : K, ∀ x, D x = c • x := by
  obtain ⟨x,c,_,nx,eq⟩ := Neighbor.fixed_eigen witness D
    (fun x hx g hg => by rw [comm,hx g hg])
  have st : Stable τ (D.eigenspace c) := by
    intro g y hy
    rw [Module.End.mem_eigenspace_iff,← comm,Module.End.mem_eigenspace_iff.mp hy,map_smul]
  have top := irr _ st ((Submodule.ne_bot_iff _).mpr ⟨x,Module.End.mem_eigenspace_iff.mpr eq,nx⟩)
  exact ⟨c,fun y => Module.End.mem_eigenspace_iff.mp (by rw [top]; trivial)⟩

private def lin {H V : Type} [Group H] [AddCommGroup V] [Module K V]
    (σ : H →* V ≃ₗ[K] V) : Representation K H V where
  toFun g := (σ g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' := by intro g h; rw [map_mul]; rfl

include irr witness in
theorem local_density (a : End K E) (s : Finset E) :
    ∃ b : End K X, ∀ f : localMaps v π τ, ∀ y ∈ s, f.val (a y) = b (f.val y) := by
  classical
  let σ := lin τ
  let ρ := lin (π.comp v.incl)
  have : σ.IsIrreducible := SimpleTrace.irreducible σ irr
  let M := σ.asModule
  let e := σ.asModuleEquiv
  have scalar (f : End K[G] M) : ∃ c : K, ∀ x : M, f x = c • x := by
    let F : End K E := e.toLinearMap.comp ((f.restrictScalars K).comp e.symm.toLinearMap)
    have commute (g : G) (x : E) : τ g (F x) = F (τ g x) := by
      have h := map_smul f (MonoidAlgebra.of K G g) (e.symm x)
      have eq : σ.asAlgebraHom (MonoidAlgebra.of K G g) (F x) =
          F (σ.asAlgebraHom (MonoidAlgebra.of K G g) x) := h.symm
      rw [Representation.asAlgebraHom_of] at eq
      exact eq
    obtain ⟨c,hc⟩ := local_schur τ irr witness F commute
    exact ⟨c,fun x => hc (e x)⟩
  let d : End (End K[G] M) M := {
    toFun x := e.symm (a (e x))
    map_add' := by intros; simp
    map_smul' := by
      intro f x
      obtain ⟨c,hc⟩ := scalar f
      change e.symm (a (e (f x))) = f _
      rw [hc,hc,map_smul,map_smul,map_smul] }
  obtain ⟨r,hr⟩ := jacobson_density d (s.image e.symm)
  refine ⟨ρ.asAlgebraHom r,fun f y hy => ?_⟩
  have eq : a y = σ.asAlgebraHom r y := hr _ (Finset.mem_image_of_mem _ hy)
  rw [eq]
  clear eq hr
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [Representation.asAlgebraHom_of,Representation.asAlgebraHom_of]; exact f.property g y
  | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul _ _ ha => simp only [map_smul,LinearMap.smul_apply,ha]

end
end ACSP.ClassSet
