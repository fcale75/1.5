import ACSP.KernelComparison
import ACSP.OddPlaneTheorem

/-!
# The odd ramification argument for the kernel of a lattice

Start with the diagonal homomorphism of rational points into the
finite adelic group and a compact open subgroup U. The conclusion
concerns the kernel of the canonical map from the profinite
completion of the preimage of U to U.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Kernel Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (ρ : R →* G) (U : OpenSubgroup G)

theorem compact_kernel (cp : IsCompact (U : Set G)) : CompactSpace (p ρ U).ker := by
  apply isCompact_iff_compactSpace.mp
  exact (compact ρ U cp).of_isClosed_subset
    (isClosed_singleton.preimage (projection_continuous ρ (cosetAction ρ U)))
    (fun x hx => show p ρ U x ∈ U by rw [MonoidHom.mem_ker.mp hx]; exact U.one_mem)

theorem open_basis (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [TotallyDisconnectedSpace C] [CompactSpace C] : NonarchimedeanGroup C := by
  constructor
  intro W hW
  obtain ⟨V,sub,op,one⟩ := mem_nhds_iff.mp hW
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  exact ⟨N.toOpenSubgroup,hN.trans sub⟩

variable {F D K A T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [CharZero D] [Algebra F D] [Field K] [CharZero K] [NormedDivisionRing A] [StarRing A]
    [Algebra K A] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]
    [Group T] [TopologicalSpace T] [TotallyDisconnectedSpace G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : OddDivision.Ramified B K A}
    [Group.IsPerfect (r.group d)] [IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))]
    [Group.IsPerfect (B.hermitian d).group]

set_option maxHeartbeats 900000 in
theorem odd_plane (ρ : (B.hermitian d).group →* G)
    (U : OpenSubgroup G) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (definite : B.definite) (norm : B.NormTheorem)
    (input : OddDivision.Arithmetic r (p ρ U) (j ρ U) T)
    (κ : (p ρ U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf ρ U) κ) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2, ∀ a : (congruence ρ U cp).ker,
      e (Additive.ofMul (Kernel.q _ a)) = (κ (kernelEquiv ρ U cp a)).toAdd := by
  obtain ⟨onto,op,proper⟩ := properties ρ U cp dense
  have := compact_kernel ρ U cp
  have := open_basis (p ρ U).ker
  obtain ⟨e,eq⟩ := OddDivision.plane_abelianization h₁ h₂ definite norm input
    onto op proper (rational_dense ρ (cosetAction ρ U)) U.toSubgroup cp (U.isOpen.mem_nhds U.one_mem)
    κ ck surj met
  exact ⟨(abEquiv (kernelEquiv ρ U cp)).trans e,fun a => eq (kernelEquiv ρ U cp a)⟩

end
end ACSP.Arithmetic
