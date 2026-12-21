import ACSP.ProductInclusion
import ACSP.PlaneEmbedding

/-!
# The local plane in higher dimension

A rational block has the expected projection at the split prime.
By density this holds on the full adelic plane. The block of one
local factor is supported at that same prime.
-/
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

variable {I : Type} [Fintype I] [DecidableEq I] {a : Fin 3 ⊕ I → Fˣ}
    {N : LocalGroups (HeightOneSpectrum (𝓞 F))} {Y : AmbientPlane B (a ∘ Sum.inl) M}
    {ρ : (B.hermitian a).group →* N.H} {U : OpenSubgroup N.H}

structure ProductPlane (Y : AmbientPlane B (a ∘ Sum.inl) M)
    (ρ : (B.hermitian a).group →* N.H) extends LocalGroups.Inclusion M N where
  rational : ∀ g, toInclusion.hom (Y.diagonal g) = ρ (B.block a g)

namespace ProductPlane
variable (E : ProductPlane Y ρ) (Q : Y.LocalActions) (x : Place B ℚ_[t])

def embedding : PlaneEmbedding Y ρ :=
  ⟨E.hom,E.continuous,E.injective,E.compact,E.rational⟩

structure At (ρ : (B.hermitian a).group →* N.H) (U : OpenSubgroup N.H)
    (x : Place B ℚ_[t]) where
  chart : GroupSp (Fin 3 ⊕ I) ℚ_[t] ≃ₜ* N.G x.prime
  scalar : ∀ g, chart (x.splitMap a g) = ρ g x.prime
  central : Centrality (p ρ U).ker (p ρ U) (N.factor x.prime).incl.range

variable {x} (W : At ρ U x) (dense : DenseRange Y.diagonal)

def At.place : N.Place (GroupSp (Fin 3 ⊕ I) ℚ_[t]) := ⟨x.prime,W.chart⟩

theorem At.rational (g : (B.hermitian a).group) :
    W.place.factor.proj (ρ g) = x.splitMap a g := by
  change W.chart.symm (ρ g x.prime) = _
  rw [← W.scalar,ContinuousMulEquiv.symm_apply_apply]

include dense in
theorem projection (g : M.H) :
    W.place.factor.proj (E.hom g) = x.splitBlock a ((Q.chart x).place.factor.proj g) := by
  refine congrFun (dense.equalizer (W.place.pr.comp E.continuous)
    ((x.block_embedding a).continuous.comp (Q.chart x).place.pr) ?_) g
  funext z
  simp only [Function.comp_apply,E.rational,W.rational,x.splitMap_block,(Q.chart x).rational]
  rfl

include dense in
theorem local_block (g : GroupSp (Fin 3) ℚ_[t]) :
    E.hom ((Q.chart x).place.factor.incl g) = W.place.factor.incl (x.splitBlock a g) := by
  have h := E.projection Q W dense ((Q.chart x).place.factor.incl g)
  rw [(Q.chart x).place.factor.left] at h
  have single :
      E.hom ((Q.chart x).place.factor.incl g) =
        (N.factor x.prime).incl (E.b x.prime ((Q.chart x).e g)) :=
    E.single x.prime ((Q.chart x).e g)
  rw [single] at h ⊢
  change W.chart.symm ((N.factor x.prime).proj ((N.factor x.prime).incl _)) = _ at h
  rw [(N.factor x.prime).left] at h
  exact congrArg (N.factor x.prime).incl (W.chart.symm_apply_eq.mp h)

def place (dense : DenseRange Y.diagonal) : PlanePlace ρ U x where
  toFactor := W.place.factor
  atRat := W.rational
  emb := W.place.embedding
  ct := W.place.part
  central := by rw [W.place.range]; exact W.central
  inside := by
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    rw [← E.local_block Q W dense]
    exact E.embedding.inside dense _

end ProductPlane
end
end ACSP.Arithmetic
