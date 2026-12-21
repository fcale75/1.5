import ACSP.ReflectionRestriction

/-! # Detecting a nontrivial linear part in a smaller congruence kernel -/
namespace ACSP.Arithmetic.Dihedral
open Levels Kernel Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {Γ G Δ : Type} [Group Γ] [Group G] [Group Δ] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : Γ →* G} {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    (i : lattice ρ U →* Δ)

variable {k : Type} [Field k] {S : Subgroup Γ}

theorem witness (f : Hat Δ →* Aff k) (lc : IsLocallyConstant f)
    (persist : ∀ V : Set G, IsOpen V → 1 ∈ V →
      ∃ z : lattice ρ U, z.val ∈ S ∧ ρ z.val ∈ V ∧
        lin (f (inclusion Δ (i z))) ≠ 1) :
    ∃ x ∈ inside ρ U S, lin (f (onKernel cp i x)) ≠ 1 := by
  let K := (S.map (j ρ U)).topologicalClosure
  let a := fun z : level ρ U => lin (f (onLevel cp i z))
  have la : IsLocallyConstant a := (lc.comp lin).comp_continuous (cont_level cp i)
  let B := {z : level ρ U | z.val ∈ K ∧ a z ≠ 1}
  have : CompactSpace (level ρ U) := isCompact_iff_compactSpace.mp (compact ρ U cp)
  have cb : IsCompact B := ((Subgroup.isClosed_topologicalClosure _ |>.preimage
    continuous_subtype_val).inter (la.isOpen_fiber 1).isClosed_compl).isCompact
  let d : level ρ U → G := fun z => p ρ U z.val
  have cd : Continuous d := (projection_continuous _ _).comp continuous_subtype_val
  have mem : (1 : G) ∈ d '' B := by
    by_contra fail
    obtain ⟨z,hz,small,ne⟩ := persist _ (cb.image cd).isClosed.isOpen_compl fail
    apply small
    refine ⟨atLattice ρ U z,⟨Subgroup.le_topologicalClosure _ ⟨z.val,hz,rfl⟩,?_⟩,rfl⟩
    unfold a
    rw [at_lattice]
    exact ne
  obtain ⟨z,⟨hz,ne⟩,one⟩ := mem
  exact ⟨⟨z.val,MonoidHom.mem_ker.mpr one⟩,hz,ne⟩

variable {T : Subgroup Γ}
theorem conjugate_witness (h : PrimeInvariance ρ U)
    (f : Hat Δ →* Aff k) (lc : IsLocallyConstant f)
    (g : Γ) (conj : ∀ z ∈ S, g*z*g⁻¹ ∈ T)
    (nontrivial : ∃ x ∈ inside ρ U S, lin (f (onKernel cp i x)) ≠ 1) :
    ∃ x ∈ inside ρ U T, lin (f (onKernel cp i x)) ≠ 1 := by
  obtain ⟨x,hx,ne⟩ := nontrivial
  refine ⟨j ρ U g • x,conjugate_inside g conj x hx,?_⟩
  let χ : (p ρ U).ker →* kˣ := SemidirectProduct.rightHom.comp (f.comp (onKernel cp i))
  have l : IsLocallyConstant χ :=
    (lc.comp (fun z : Aff k => z.right)).comp_continuous (cont_kernel cp i)
  have eq := same_character χ l (h.central cp (j ρ U g) x)
  exact fun t => ne ((congrArg Units.val eq).symm.trans t)

end
end ACSP.Arithmetic.Dihedral
