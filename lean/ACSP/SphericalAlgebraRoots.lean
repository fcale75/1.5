import ACSP.SphericalAlgebraChart

/-! # Spherical polynomials from algebra splittings and the positive square root -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
open LocalGroups Hecke HeightOneSpectrum
namespace FiniteIsometries
open SplitReduction
set_option maxHeartbeats 2400000

open Weil FiniteIdeles
variable (J : LocalAlgebras B P)

variable {X : Type} [AddCommGroup X] [Module ℂ X] (σ : L.H →* X ≃ₗ[ℂ] X)

/-- Two unramified inducing characters, using a splitting of algebras.
The modulus uses the positive square root of the residue cardinality. -/
def sphericalRoots (v : Pl) (s : ℂˣ) (a b : ℂ) : Prop :=
  ∃ (δ : B.completed v ≃ₐ[v.adicCompletion F] Two (v.adicCompletion F))
    (adj : ∀ x, δ (star x) = adjugate (δ x))
    (lev : ∀ g, g ∈ L.K v ↔ integralGL (v.adicCompletionIntegers F).toSubring (chart J δ g))
    (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (_ : Nontrivial Y)
    (τ : L.G v →* Y ≃ₗ[ℂ] Y),
    Smooth τ ∧ Admissible τ ∧ (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) ∧
    IsTensorFactor (L.factor v) σ τ ∧ (∃ x ∈ fixedSpace τ (L.K v).toSubgroup, x ≠ 0) ∧
    s.val = (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ) ∧
    ∃ (χ ξ : (v.adicCompletion F)ˣ →* ℂˣ),
      ComplexInduction (N := P.norms) (algebraChart J δ adj lev) τ s χ ξ ∧
      ∃ π : (v.adicCompletion F)ˣ, Valued.v π.val = WithZero.exp (-1 : ℤ) ∧
        a = (χ π).val ∧ b = (ξ π).val

open Polynomial
variable {σ}
theorem spherical_polynomial (sm : Smooth σ) (ad : Admissible σ)
    (irr : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤) (odd : AwayFromTwo v)
    {q : Polynomial ℂ} (sat : NormalizedSatake P.norms σ v q) :
    ∃ (s : ℂˣ) (a b : ℂ), sphericalRoots J σ v s a b ∧
      q = (Polynomial.X - C (s.val*a)) * (Polynomial.X - C (s.val*b)) := by
  have h : ∃! p, NormalizedSatake P.norms σ v p :=
    ⟨q,sat,fun _ h => NormalizedSatake.unique J odd irr h sat⟩
  obtain ⟨⟨U⟩,x,nx,fx⟩ := (NormalizedSatake.existsUnique_iff J odd sm ad irr).mp h
  obtain ⟨δ,adj,lev⟩ := integral_splitting J U
  let M := algebraChart J δ adj lev
  let box : L.Box := ⟨L.K,fun i => isCompact_iff_compactSpace.mpr (L.compact i),
    Eventually.of_forall (fun _ => rfl)⟩
  have : LocallyCompactSpace L.H := box.level_compact.locallyCompactSpace_of_mem_nhds_of_group
    (box.level.isOpen.mem_nhds box.level.one_mem)
  have hx : x ∈ fixedSpace (σ.comp (L.factor v).incl) (L.K v).toSubgroup := fx
  obtain ⟨Y,nt,τ,sn,adm,ir,ex,cover,factor⟩ := smooth_tensor_factor (L.factor v) σ
    (L.inclusion v) sm irr (U := L.K v) (isCompact_iff_compactSpace.mpr (L.compact v))
    hx nx (L.projection v) ad
  obtain ⟨s,pos,sq⟩ := positive_half v
  obtain ⟨χ,ξ,ind⟩ := M.normalized_induction sn adm ir ex s
  obtain ⟨π,hπ⟩ := Standard.exists_uniformizer v (F := F)
  refine ⟨s,(χ π).val,(ξ π).val,
    ⟨δ,adj,lev,↥Y,inferInstance,inferInstance,nt,τ,sn,adm,ir,factor,ex,pos,χ,ξ,ind,π,hπ,rfl,rfl⟩,?_⟩
  exact NormalizedSatake.unique J odd irr sat
    ⟨M,↥Y,inferInstance,inferInstance,τ,ir,ex,factor,s,χ,ξ,sq,ind,π,hπ,rfl⟩

end FiniteIsometries
end
end ACSP.Arithmetic
