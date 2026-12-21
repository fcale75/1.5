import ACSP.PlaneInputs
import ACSP.SplitFrame
import ACSP.ProductTransport

/-!
# The split level map attached to a frame

The lift uses the given local subgroups of the unitary adelic group.
At the auxiliary place equality of local images identifies the two
special linear groups.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp Picard Topology Filter Depth
noncomputable section

variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : PlaneFactors r d v G T}

/-- These data are independent of the existence of any division place. -/
structure SplitPlaces (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t])
    (G : Type) [Group G] [TopologicalSpace G] where
  split : (F →ₐ[ℚ] ℚ_[t]) → Factor (GroupSp (Fin 3) ℚ_[t]) G
  disjoint : ∀ i j, i ≠ j → ∀ x, (split i).proj ((split j).incl x) = 1
  cont : ∀ i, Continuous (split i).incl
  part : ∀ i, Continuous (split i).part

def PlaneFactors.atSplit (f : PlaneFactors r d v G T) : SplitPlaces v G :=
  ⟨f.split,f.disjoint,f.cont,f.part⟩

namespace SplitPlaces
variable (S : SplitPlaces v G)

def J : Factors ℚ_[t] G (F →ₐ[ℚ] ℚ_[t]) where
  j i := (S.split i).incl
  inj i := (S.split i).injective
  apart i j h a b := (S.split i).apart a _ (S.disjoint i j h b)
  split i g := by
    let l := S.split i
    refine ⟨g * (l.incl (l.proj g))⁻¹,l.proj g,inv_mul_cancel_right _ _ |>.symm,fun h => ?_⟩
    apply Commute.symm
    apply l.apart
    rw [map_mul,map_inv,l.left,mul_inv_cancel]

def family : FactorFamily (F →ₐ[ℚ] ℚ_[t]) (GroupSp (Fin 3) ℚ_[t]) G :=
  ⟨S.split,S.disjoint⟩

variable {C : Type} [Group C]

def BasisAt (z : B.PlaneFrame d) (η : C →* G)
    (σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* C) : Prop :=
  ∃ a : (F →ₐ[ℚ] ℚ_[t]) → GroupSp (Fin 3) ℚ_[t],
    (∀ i, (v i).Conjugates z (a i)) ∧
    ∀ y, η (σ y) = S.family.product a * inLevi S.J y * (S.family.product a)⁻¹

variable [TopologicalSpace C] [IsTopologicalGroup G] [TopologicalSpace D]

theorem near_at_split (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (ct : ∀ i, (v i).continuousAtPlace)
    {U : Set G} (hu : U ∈ 𝓝 1) :
    ∀ᶠ z : B.PlaneFrame d in B.frames d, ∃ a, S.family.product a ∈ U ∧
      ∀ i, (v i).Conjugates z (a i) :=
  S.family.simultaneous S.cont (fun i => (v i).Conjugates)
    (fun i _ hw => (v i).nearby h₁ h₂ (ct i) hw) hu

omit [TopologicalSpace D] in
theorem basis_lift (z : B.PlaneFrame d) (η : C →* G) (emb : IsEmbedding η)
    (span : ∀ i, ((v i).subgroup z).map (S.split i).incl ≤ η.range)
    (a : (F →ₐ[ℚ] ℚ_[t]) → GroupSp (Fin 3) ℚ_[t]) (test : ∀ i, (v i).Conjugates z (a i)) :
    ∃ σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* C,
      Continuous σ ∧ S.BasisAt z η σ ∧ ∀ y,
        η (σ y) = S.family.product a * inLevi S.J y * (S.family.product a)⁻¹ := by
  obtain ⟨σ,c,e⟩ := S.family.lift (specialLevi (Fin 3) ℚ_[t]) S.cont
    embedding_specialLevi.continuous a (fun i => (v i).subgroup z) η emb test span
  exact ⟨σ,c,⟨a,test,e⟩,e⟩

end SplitPlaces
end
end ACSP.OddDivision
