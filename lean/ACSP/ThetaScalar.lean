import ACSP.EvaluationAction
import ACSP.OppositePoints
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Removing the scalar on the initial cohomology

Use coefficient operators of the theta group representation, so that
irreducibility refers to the group scheme, including its infinitesimal
part. Inversion supplies an evaluation which is one. An automorphism
commuting with inversion and respecting the rigidification preserves
this evaluation, forcing its scalar to be one.
-/
namespace ACSP.Inversion
open Module
noncomputable section

variable {k W : Type} [Field k] [AddCommGroup W] [Module k W]

structure IrreducibleOperators (k W : Type) [Field k] [AddCommGroup W] [Module k W] where
  finite : FiniteDimensional k W
  operators : Set (Module.End k W)
  irreducible : ∀ E : Submodule k W, E ≠ ⊥ →
    (∀ T ∈ operators, ∀ x ∈ E, T x ∈ E) → E = ⊤

theorem IrreducibleOperators.scalar [IsAlgClosed k] (D : IrreducibleOperators k W)
    (f : Module.End k W) (comm : ∀ T ∈ D.operators, Commute f T) :
    ∃ c : k, ∀ z, f z = c • z := by
  cases subsingleton_or_nontrivial W with
  | inl h => exact ⟨0,fun _ => h.elim _ _⟩
  | inr h =>
    have := D.finite
    obtain ⟨c,hc⟩ := f.exists_eigenvalue
    have eq : f.eigenspace c = ⊤ := by
      apply D.irreducible _ hc
      intro T ht x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [← Module.End.mul_apply,(comm T ht).eq,Module.End.mul_apply,hx,map_smul]
    exact ⟨c,fun z => Module.End.mem_eigenspace_iff.mp (eq ▸ Submodule.mem_top : z ∈ f.eigenspace c)⟩

namespace Action
variable {R N Z : Type} [Group R] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} (A : Action E R) {s g : A.Δ}

theorem scalar_one (comm : Commute (g : A.Δ) s) {z : Z} {c : k}
    (value : E.Value (A.middle s).toLinearMap z 1)
    (scalar : A.classes g z = c • z) : c = 1 := by
  have a := value.pullback (A.middle g).toLinearMap (A.classes g).toLinearMap
    (A.rigid g) (t := (A.middle s).toLinearMap)
    (fun w => LinearEquiv.congr_fun (comm.map A.middle).eq w) (A.over g)
  rw [LinearEquiv.coe_coe,scalar] at a
  have h := (value.smul c).unique (A.rigid s) a
  rwa [mul_one] at h

theorem trivial_of_square [CharP k 2] [IsAlgClosed k] (U : Submodule k Z)
    (T₀ : IrreducibleOperators k U) (stable : ∀ z ∈ U, A.classes g z ∈ U)
    (comm : ∀ T ∈ T₀.operators, Commute ((A.classes g).toLinearMap.restrict stable) T)
    (central : Commute g s) {V : Cover k} (L : V.Square)
    (pull : Pull L.seq E V.onIdeal (A.middle s).toLinearMap)
    (mem : ∀ x, pull.classes x ∈ U) : ∀ z ∈ U, A.classes g z = z := by
  obtain ⟨c,h⟩ := T₀.scalar _ comm
  have scalar (z : Z) (hz : z ∈ U) : A.classes g z = c • z :=
    congrArg Subtype.val (h ⟨z,hz⟩)
  obtain ⟨x,val,_⟩ := L.witness
  have one := A.scalar_one central
    (val.pullback pull.middle pull.classes pull.base pull.comm pull.over) (scalar _ (mem x))
  intro z hz
  rw [scalar z hz,one,one_smul]

end Action
end
end ACSP.Inversion
