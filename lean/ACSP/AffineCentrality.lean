import ACSP.FiniteAdelicPoints
import ACSP.CentralChange

/-! # Centrality on the affine group over the finite adele ring -/
namespace ACSP.Arithmetic
open Topology
noncomputable section
variable {G L X : Type} [Group G] [Group L] [TopologicalSpace L] [TopologicalSpace X]

def inCoordinates (e : G ≃* L) (p : G → X)
    (emb : IsClosedEmbedding (fun y => p (e.symm y))) :
    letI := TopologicalSpace.induced p inferInstance
    L ≃ₜ* G := by
  letI := TopologicalSpace.induced p inferInstance
  have ind : IsInducing p := IsInducing.induced p
  have ct : Continuous e.symm := ind.continuous_iff.mpr emb.continuous
  have ce : Continuous e := by
    apply emb.isInducing.continuous_iff.mpr
    have eq : (fun y => p (e.symm y)) ∘ e = p := by ext x; simp
    rw [eq]
    exact ind.continuous
  exact ⟨e.symm,ct,ce⟩

end
end ACSP.Arithmetic

namespace ACSP.Arithmetic
open Topology
noncomputable section
variable {R S G L X : Type} [Group R] [Group S] [Group G] [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] [TotallyDisconnectedSpace L]
    [TopologicalSpace X]

theorem central_in_coordinates (ρ : R →* G) (δ : S →* L)
    (H : Subgroup G) (J : Subgroup L) [J.Normal]
    (cl : IsClosed (J : Set L)) (α : S ≃* R) (e : G ≃* L)
    (eq : ∀ s, e (ρ (α s)) = δ s) (part : ∀ x, x ∈ H ↔ e x ∈ J)
    (p : G → X) (emb : IsClosedEmbedding (fun y => p (e.symm y)))
    (h : letI := TopologicalSpace.induced p inferInstance
         ∀ [IsTopologicalGroup G], CentralModulo ρ H) : CentralModulo δ J := by
  let _ := TopologicalSpace.induced p inferInstance
  let v := (inCoordinates e p emb).symm
  have ct : Continuous e := v.continuous
  let _ : IsTopologicalGroup G := IsInducing.isTopologicalGroup e v.toHomeomorph.isInducing
  let _ : TotallyDisconnectedSpace G := by
    constructor
    exact isTotallyDisconnected_of_image ct.continuousOn e.injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have ch : IsClosed (H : Set G) := by
    rw [show (H : Set G) = e ⁻¹' (J : Set L) from Set.ext part]
    exact cl.preimage ct
  apply CentralModulo.transport ch cl α.symm v _ part h
  intro x
  change δ (α.symm x) = e (ρ x)
  simpa only [MulEquiv.apply_symm_apply] using (eq (α.symm x)).symm

end
end ACSP.Arithmetic

namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "M" => groups B d
local notation "T" => factors B d
local notation "A" => 𝔸ᶠ[F]

local notation "Hₐ" => herm B.a B.b d 𝔸ᶠ[F]

namespace Affine
variable (a b : F)

def mapToAdeles := ScalarPoints.push a b d (RingHom.id F) (algebraMap F A) (algebraMap F A) rfl

def supported (v : HeightOneSpectrum (𝓞 F)) : Subgroup (herm a b d 𝔸ᶠ[F]).group :=
  ⨅ w : {w : Pl // w ≠ v}, (ScalarPoints.push a b d (algebraMap F A)
    (algebraMap F (w.val.adicCompletion F)) (component w.val).toRingHom
      (component w.val).comp_algebraMap).ker

def centrality (σ : F →+* ℝ) : Prop :=
  2 ≤ Fintype.card I → ScalarPoints.AffineForm a b d → ScalarPoints.GeometricTypeC a b d →
  Nonempty (ScalarPoints.SplitLine (σ a) (σ b) (localDiagonal d σ)) →
  ∀ v : Pl, let j := algebraMap F (v.adicCompletion F)
    Nonempty (ScalarPoints.SplitLine (j a) (j b) (localDiagonal d j)) →
    letI := TopologicalSpace.induced (entries (R := A) a b d) inferInstance
    ∀ [IsTopologicalGroup (herm a b d 𝔸ᶠ[F]).group],
      CentralModulo (mapToAdeles d a b) (supported d a b v)

end Affine

theorem supported_iff (v : HeightOneSpectrum (𝓞 F)) (x : (Hₐ).group) :
    x ∈ Affine.supported d B.a B.b v ↔ adelicPoints B d x ∈ ((M).factor v).incl.range := by
  rw [Affine.supported,Subgroup.mem_iInf]
  constructor
  · intro h
    refine ⟨((M).factor v).proj (adelicPoints B d x),?_⟩
    apply RestrictedProduct.ext
    intro w
    change ((M).factor w).proj (((M).factor v).incl (((M).factor v).proj (adelicPoints B d x))) = ((M).factor w).proj (adelicPoints B d x)
    by_cases e : w = v
    · subst w
      exact ((M).factor v).left _
    rw [LocalGroups.disjoint _ e]
    exact (MonoidHom.mem_ker.mp (h ⟨w,e⟩)).symm
  rintro ⟨y,hy⟩ w
  apply MonoidHom.mem_ker.mpr
  have hw := (M).disjoint w.property y
  rw [hy] at hw
  exact hw

theorem from_affine {σ : F →+* ℝ} (h : Affine.centrality d B.a B.b σ) :
    TypeCCentrality B d σ := by
  intro n typ real v fin
  let _ := ((M).factor v).normal
  have result := central_in_coordinates (Affine.mapToAdeles d B.a B.b) (diagonal B d)
    (Affine.supported d B.a B.b v) ((M).factor v).incl.range
    (factor_closed _ ((M).inclusion v) ((M).projection v))
    (ScalarPoints.rational d B) (adelicPoints B d) (adelic_diagonal B d)
    (supported_iff B d v) (entries (R := A) B.a B.b d) (adelic_topology B d)
    (h n (ScalarPoints.affine_form B.a B.b d) typ.1 real v fin)
  obtain ⟨_,U,cp,cen⟩ := result
  exact ⟨U,cp,cen⟩

end
end ACSP.Arithmetic.FiniteIsometries
