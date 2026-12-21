import ACSP.PlaneTransfer
import ACSP.AdelicPlane

/-!
# Theorem B with odd ramification, in any quaternionic dimension

The coordinates are the negative line, two positive lines, and any
finite set of further positive lines. The diagonal is normalized on
the positive lines. The arithmetic input on the plane is exactly the
same as for the three-coordinate case. The metaplectic character
and rational perfectness are needed only for the ambient group.
-/
namespace ACSP.Arithmetic
open Sp Topology Detection Kernel Hermitian Hermitian.QuaternionModel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {r : Ramified B K A}
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    [CharZero D] [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]

section Plane
variable {d : Fin 3 → Fˣ} {ρ : (B.hermitian d).group →* G} {U : OpenSubgroup G}
    [Group.IsPerfect (r.group d)] [IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))]

set_option maxHeartbeats 600000 in
theorem AdelicHypotheses.vanish (input : AdelicHypotheses r ρ U T)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      ∀ x : X (GroupOf ρ U) (p ρ U).ker k, x = 0 := by
  have props := properties ρ U cp dense
  have := compact_kernel ρ U cp
  intro ℓ hl
  have : Fact ℓ.Prime := ⟨hl⟩
  exact ⟨Coeff ℓ,inferInstance,inferInstance,(input.restrictions cp hd norm).vanish
    h₁ h₂ hd norm props.1 props.2.1 props.2.2 (rational_dense ρ (cosetAction ρ U))
    U.toSubgroup cp (U.isOpen.mem_nhds U.one_mem) ℓ⟩

end Plane

variable {J : Type} [Fintype J] [DecidableEq J] {d : Fin 3 ⊕ J → Fˣ}
    [Group.IsPerfect (r.group (d ∘ Sum.inl))]
    [IsSimpleGroup (r.group (d ∘ Sum.inl) ⧸ Subgroup.center (r.group (d ∘ Sum.inl)))]
    [Group.IsPerfect (B.hermitian d).group] {n : ℕ} [Fact n.Prime] {v : Place B ℚ_[n]}

set_option maxHeartbeats 1100000 in
theorem odd_adelic (ρ : (B.hermitian d).group →* G)
    (U : OpenSubgroup G) (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (positive : ∀ i, i ≠ Sum.inl 0 → d i = 1) (hd : B.definite) (norm : B.NormTheorem)
    (a : PlanePlace ρ U v)
    (input : AdelicHypotheses r (planeDiagonal ρ) (planeLevel ρ U) T)
    (κ : (p ρ U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf ρ U) κ) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2, ∀ x : (congruence ρ U cp).ker,
      e (Additive.ofMul (Kernel.q _ x)) = (κ (kernelEquiv ρ U cp x)).toAdd :=
  from_coordinates cp dense positive hd norm a κ ck surj met
    (input.vanish (sublevel_compact _ _ _ cp) (plane_dense ρ)
      (positive _ (by simp)) (positive _ (by simp)) hd norm)

end
end ACSP.Arithmetic
