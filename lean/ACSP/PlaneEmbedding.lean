import ACSP.CharacterTransfer
import ACSP.PlaneTransfer
import ACSP.PlaneChart

/-! # Passing from the restricted product of the plane to its closure -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

variable {I G : Type} [Fintype I] [DecidableEq I] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {a : Fin 3 ⊕ I → Fˣ}
    {Y : AmbientPlane B (a ∘ Sum.inl) M}
    {ρ : (B.hermitian a).group →* G}

structure PlaneEmbedding (Y : AmbientPlane B (a ∘ Sum.inl) M)
    (ρ : (B.hermitian a).group →* G) where
  b : M.H →* G
  ct : Continuous b
  inj : Function.Injective b
  compact : ∀ S : Set G, IsCompact S → IsCompact (b ⁻¹' S)
  rational : ∀ g, b (Y.diagonal g) = ρ (B.block a g)

namespace PlaneEmbedding
variable (e : PlaneEmbedding Y ρ) (U : OpenSubgroup G) (dense : DenseRange Y.diagonal)

def level : OpenSubgroup M.H where
  toSubgroup := U.toSubgroup.comap e.b
  isOpen' := U.isOpen.preimage e.ct

omit [NumberField F] [DecidableEq I] [IsTopologicalGroup G] in
theorem level_compact (cp : IsCompact (U : Set G)) : IsCompact (e.level U : Set M.H) :=
  e.compact _ cp

omit [NumberField F] [DecidableEq I] in
include dense in
theorem inside (g : M.H) : e.b g ∈ planeGroup ρ := by
  refine dense.induction_on (p := fun x => e.b x ∈ planeGroup ρ) g
    ((Subgroup.isClosed_topologicalClosure _).preimage e.ct) ?_
  intro h
  rw [e.rational]
  exact Subgroup.le_topologicalClosure _ ⟨_,⟨_,rfl⟩,rfl⟩

variable [TotallyDisconnectedSpace G] [T2Space G]

set_option maxHeartbeats 700000 in
omit [NumberField F] [DecidableEq I] in
include dense in
theorem vanish {k : Type} [Field k] (cp : IsCompact (U : Set G))
    (zero : invariantCharacters Y.diagonal (e.level U) k) :
    invariantCharacters (planeDiagonal ρ) (planeLevel ρ U) k := by
  let η := e.b.codRestrict (planeGroup ρ) (e.inside dense)
  have ct : Continuous η := e.ct.subtype_mk _
  have inj : Function.Injective η := fun _ _ h => e.inj (congrArg Subtype.val h)
  exact change_target_vanish Y.diagonal (e.level U) (e.level_compact U cp)
    (planeDiagonal ρ) (planeLevel ρ U) (sublevel_compact _ _ _ cp) ct inj
    (fun x => Subtype.ext (e.rational x).symm) (fun _ => Iff.rfl) zero

end PlaneEmbedding
end
end ACSP.Arithmetic
