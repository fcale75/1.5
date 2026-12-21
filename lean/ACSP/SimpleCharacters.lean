import ACSP.SimpleTrace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Comparing a simple representation with a dual by its traces

We work over the coefficient field itself. In positive characteristic
the simplicity of both representations is essential.
-/
namespace ACSP.SimpleTrace
open Module Representation
open scoped MonoidAlgebra
noncomputable section
variable {k G V W : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

theorem irreducible [Nontrivial V] (ρ : Representation k G V)
    (h : ∀ L : Submodule k V, (∀ g y, y ∈ L → ρ g y ∈ L) → L ≠ ⊥ → L = ⊤) :
    IsIrreducible ρ := by
  have ne : (⊥ : Subrepresentation ρ) ≠ ⊤ :=
    fun e => bot_ne_top (α := Submodule k V) (congrArg Subrepresentation.toSubmodule e)
  refine (isSimpleOrder_iff _).mpr ⟨⟨_,_,ne⟩,fun L => ?_⟩
  by_cases zero : L.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.ext zero)
  · exact Or.inr (Subrepresentation.ext (h _ (fun g _ hx => L.apply_mem_toSubmodule g hx) zero))

variable [FiniteDimensional k V] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)

theorem dual_simple [Nontrivial V] [IsIrreducible ρ] : IsIrreducible ρ.dual := by
  apply irreducible
  intro L st nz
  let A : Subrepresentation ρ := {
    toSubmodule := L.dualCoannihilator
    apply_mem_toSubmodule := by
      intro g v hv
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro φ hφ
      have h := (Submodule.mem_dualCoannihilator _).mp hv _ (st g⁻¹ φ hφ)
      rw [dual_apply,inv_inv] at h
      exact h }
  have ann := Subspace.dualCoannihilator_dualAnnihilator_eq (W := L)
  change A.toSubmodule.dualAnnihilator = L at ann
  rcases IsSimpleOrder.eq_bot_or_eq_top A with e | e
  · rw [e] at ann
    exact ann.symm.trans Submodule.dualAnnihilator_bot
  · rw [e] at ann
    exact (nz (ann.symm.trans Submodule.dualAnnihilator_top)).elim

variable [IsAlgClosed k] [IsIrreducible ρ] [IsIrreducible σ]

theorem of_traces (h : ∀ g, LinearMap.trace k V (ρ g) = LinearMap.trace k W (σ g)) :
    ∃ e : V ≃ₗ[k] W, ∀ g y, e (ρ g y) = σ g (e y) := by
  have tr (a : k[G]) :
      LinearMap.trace k V (ρ.asAlgebraHom a) = LinearMap.trace k W (σ.asAlgebraHom a) := by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [asAlgebraHom_of,asAlgebraHom_of,h]
    | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | smul _ _ ha => rw [map_smul,map_smul,map_smul,map_smul,ha]
  have eqv : Nonempty (ρ.asModule ≃ₗ[k[G]] σ.asModule) := by
    apply equivalent (k := k)
    exact tr
  obtain ⟨f⟩ := eqv
  let e := ρ.asModuleEquiv.symm.trans ((f.restrictScalars k).trans σ.asModuleEquiv)
  refine ⟨e,fun g y => ?_⟩
  have eq := f.map_smul (MonoidAlgebra.of k G g) (ρ.asModuleEquiv.symm y)
  change e (ρ.asAlgebraHom (MonoidAlgebra.of k G g) y) =
    σ.asAlgebraHom (MonoidAlgebra.of k G g) (e y) at eq
  rwa [asAlgebraHom_of,asAlgebraHom_of] at eq

theorem dual_of_traces [Nontrivial V]
    (h : ∀ g, LinearMap.trace k V (ρ g⁻¹) = LinearMap.trace k W (σ g)) :
    ∃ e : Dual k V ≃ₗ[k] W, ∀ g φ, e (φ.comp (ρ g⁻¹)) = σ g (e φ) := by
  have := dual_simple ρ
  apply of_traces ρ.dual σ
  intro g
  rw [dual_apply,LinearMap.trace_transpose',h]

end
end ACSP.SimpleTrace
