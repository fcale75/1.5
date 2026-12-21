import ACSP.CentralKernel

/-! # A nonzero relative class from a central extension split on rational points -/
namespace ACSP.Kernel
open ACSP.Detection Topology
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]

attribute [local instance] conjugation
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BaireSpace G]
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [TotallyDisconnectedSpace E] {ρ : R →* G} {p : E →* G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BaireSpace G] in
/-- A nonidentity element of the compact central kernel is detected
by a continuous invariant character. -/
theorem detect_central [CompactSpace p.ker] (cen : p.ker ≤ Subgroup.center E)
    (x : p.ker) (ne : x.val ≠ 1) : ∃ f : circleCharacters E p.ker, f.val x ≠ 0 := by
  have := Arithmetic.open_basis p.ker
  let : CommGroup p.ker :=
    { (inferInstance : Group p.ker) with
      mul_comm := fun a b => Subtype.ext ((Subgroup.mem_center_iff.mp (cen b.property)) a.val) }
  have : NonarchimedeanAddGroup (Additive p.ker) := by
    constructor
    intro W hW
    obtain ⟨V,h⟩ := NonarchimedeanGroup.is_nonarchimedean (Additive.ofMul ⁻¹' W) hW
    exact ⟨⟨V.toSubgroup.toAddSubgroup,V.isOpen⟩,h⟩
  have nz : Additive.ofMul x ≠ 0 := fun e => ne (congrArg Subtype.val (Additive.ofMul.injective e))
  obtain ⟨χ,lc,hχ⟩ := Characters.separate nz
  let f := fun a : p.ker => toCircle (χ (Additive.ofMul a))
  have mem : f ∈ circleCharacters E p.ker := by
    refine ⟨fun a b => ?_,(lc.comp toCircle).continuous,fun g a => ?_⟩
    · simp only [f,ofMul_mul,map_add]
    have e : g • a = a := by
      apply Subtype.ext
      change g*a.val*g⁻¹ = a.val
      rw [Subgroup.mem_center_iff.mp (cen a.property),mul_inv_cancel_right]
    rw [e]
  exact ⟨⟨f,mem⟩,fun h => hχ (toCircle_injective (h.trans (map_zero toCircle).symm))⟩

/-- No order for the kernel is prescribed. A single nontrivial central
element which is a limit of products of commutators suffices. -/
theorem nonzero_of_extension [CompactSpace p.ker] (cen : p.ker ≤ Subgroup.center E)
    (j : R →* E) (eq : ∀ r, p (j r) = ρ r)
    (ct : Continuous p) (op : IsOpenMap p) (onto : Function.Surjective p)
    (U : OpenSubgroup E) (cp : IsCompact (U : Set E))
    (x : p.ker) (ne : x.val ≠ 1) (der : x.val ∈ (commutator E).topologicalClosure) :
    Nontrivial (MeasurableMeta ρ) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨f,nf⟩ := detect_central cen x ne
  obtain ⟨b,hb⟩ := cocycle_of_character j eq ct op onto U.toSubgroup U.isOpen cp f
  have hz : Transgressed p (⟨0,zero_circle⟩ : circleCharacters E p.ker)
      (0 : splitCocycles ρ) := ⟨0,continuous_const,by simp,fun _ => rfl⟩
  refine ⟨Kernel.comparison ρ (metaClass ρ b), Kernel.comparison ρ (metaClass ρ 0),fun e => ?_⟩
  obtain ⟨χ,hχ,res⟩ := Transgressed.fiber ct hb hz (comparison_injective ρ e)
  have le : (commutator E).topologicalClosure ≤ χ.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χ)
      (isClosed_singleton.preimage hχ)
  have val : f.val x - 0 = (χ x.val).toAdd := res x
  rw [sub_zero,MonoidHom.mem_ker.mp (le der)] at val
  exact nf val

end
end ACSP.Kernel

