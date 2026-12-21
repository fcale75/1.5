import ACSP.SphericalLocalEmbedding
import ACSP.SphericalExistence

/-! # Existence of normalized inducing characters for a spherical local factor

Apply the neighbor operator on the finite-dimensional space of integral
invariants. A functional on the resulting Jacquet module gives the
embedding by evaluation on translates. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero



open Arithmetic WithZero ClassSet.Neighbor SplitCoordinates IsLocalRing
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "κ" => ResidueField (v.adicCompletionIntegers F)
local notation "G₂" => GL (Fin 2) (K)
local notation "Δ" => GeneralLinearGroup.det

variable {Z : LocalNorms (F := F) L}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : L.G v →* Y ≃ₗ[ℂ] Y}
    (M : Standard L v (Z.norms.n v))


    (sm : Smooth τ) (ad : Admissible τ)
    (ir : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (fixed : ∃ x ∈ fixedSpace τ (L.K v).toSubgroup, x ≠ 0)

set_option maxHeartbeats 2100000 in
include sm ad ir fixed in
theorem Standard.local_borel : Nonempty (BorelTest M.chart.toMonoidHom τ) := by
  have cp : IsCompact (L.K v : Set (L.G v)) := isCompact_iff_compactSpace.mpr (L.compact v)
  have := ad (L.K v) cp
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (κ)
  choose b hb using fun u : (κ) => residue_surjective u
  obtain ⟨π,hπ⟩ := Standard.exists_uniformizer v (F := F)
  let D : Module.End ℂ Y := ∑ z : Option (κ), (τ (M.neighbor π b z)).toLinearMap
  have eq (x : Y) : D x = ∑ z : Option (κ), τ (M.neighbor π b z) x := by
    simp [D,LinearMap.sum_apply]
  obtain ⟨x,a,hx,nx,eig⟩ := fixed_eigen fixed D (by
    intro x hx
    rw [eq]
    exact M.fixed_neighbors π hπ b hb hx)
  rw [eq] at eig
  obtain ⟨l,nl,hl⟩ := compact_functional (U := (L.K v).toSubgroup) cp sm hx nx
  refine Neighbor.inducing (i := M.chart.toMonoidHom) (b := b) (π := π) ir
    (Oᵥ).mem_or_inv_mem ?_ nx (fun g hg => hx _ ((M.integral g).mpr hg)) eig ?_
    (Norms.contract_uniformizer π hπ) (Norms.generator_uniformizer π hπ) l nl
    (fun t ht => hl _ ((M.integral _).mpr (shear_integral ht)))
  · intro g
    obtain ⟨m,rfl⟩ := M.chart.surjective g
    exact ⟨m,1,(mul_one _).symm,fun _ => Commute.one_left _⟩
  intro u
  apply scalar_action ir fixed
  intro g
  obtain ⟨m,rfl⟩ := M.chart.surjective g
  exact (central_scalar u m).map M.chart

set_option maxHeartbeats 1800000 in
include sm ad ir fixed in
theorem Standard.normalized_induction (s : ℂˣ) :
    ∃ χ ξ, ComplexInduction (N := Z.norms) M τ s χ ξ := by
  obtain ⟨T⟩ := M.local_borel sm ad ir fixed
  obtain ⟨x,hx,nx⟩ := fixed
  let δ := complexHalf v s
  let f : Y →ₗ[ℂ] (GL (Fin 2) (v.adicCompletion F) → ℂ) :=
    LinearMap.pi fun g => T.f.comp (τ (M.chart g)).toLinearMap
  refine ⟨δ⁻¹ * T.α,δ * T.β,?_,f,?_,?_,?_⟩
  · intro u hu
    obtain ⟨ha,hb⟩ := M.local_unramified T ir nx hx u hu
    have one : δ u = 1 := by simp [δ,complexHalf,hu]
    simp [one,ha,hb]
  · intro y z eq
    apply sub_eq_zero.mp
    apply detects T.nz ir
    intro g
    obtain ⟨m,rfl⟩ := M.chart.surjective g
    rw [map_sub,map_sub,sub_eq_zero]
    exact congrFun eq m
  · intro h y g
    change T.f (τ (M.chart g) (τ (M.chart h) y)) = T.f (τ (M.chart (g*h)) y)
    rw [map_mul,map_mul,LinearEquiv.mul_apply]
  intro b a d hb ha hd y g
  change T.f (τ (M.chart (b*g)) y) =
    ((δ a * (δ⁻¹ * T.α) a).val * ((δ d)⁻¹ * (δ * T.β) d).val) * T.f (τ (M.chart g) y)
  rw [map_mul,map_mul,LinearEquiv.mul_apply,MonoidHom.mul_apply,MonoidHom.inv_apply,
    MonoidHom.mul_apply,mul_inv_cancel_left,inv_mul_cancel_left]
  exact T.upper b a d hb ha hd _

end
end ACSP.LocalGroups
