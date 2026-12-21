import ACSP.FiniteNormComponent
import ACSP.SplitCuspidalBasis
import ACSP.NormLocalCharacter

/-! # Nonzero cusp forms and the finite-dimensional constituents -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    {U : OpenSubgroup L.H}
    {f : Classes J.points.diagonal.range U.toSubgroup → PadicAlgCl 2}
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
local notation "C₀" => regular L.H K₂
local notation "b₀" => pullClass (Δ) U.toSubgroup K₂ f
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable (D : ClassData J.points.diagonal.range) (e : PadicAlgCl 2 ≃+* ℂ)
    (Q : SimpleQuotient (regular L.H (PadicAlgCl 2))
      (pullClass J.points.diagonal.range U.toSubgroup (PadicAlgCl 2) f))
local notation "V₀" => (cyclic (C₀) (b₀) ⧸ Q.N)
local notation "liftQ" => componentMap D e U.isOpen Q

open Sp.Line OddDivision

include D e in
theorem infinite_component (hd : B.definite) (law : B.NormTheorem)
    [Fintype (Classes (Δ) U.toSubgroup)] (cp : IsCompact (U : Set L.H))
    (ort : OrthogonalToNorms (U := U) (N) f) (nz : f ≠ 0) :
    ∃ q : SimpleQuotient (C₀) (b₀), ¬ FiniteDimensional K₂ (cyclic (C₀) (b₀) ⧸ q.N) := by
  by_contra! all
  have mem := all_components (f := f) D e U.isOpen
    ((Submodule.span K₂ (normForms (N) (Δ) U K₂)).map (pullClass (Δ) U.toSubgroup K₂))
    (fun q y => finite_norm_component J D e q hd law (all q) y)
  obtain ⟨g,hg,eq⟩ := mem
  apply ort.outside cp (squareFactors_range B J.points.diagonal) nz
  exact pullClass_injective eq ▸ hg

variable {K : Type} [Field K] [TopologicalSpace K] (r : Split Z.norms K) (O : Subring K) (m : ℕ)

theorem norm_twisted :
    (Submodule.span K₂ (normForms (N) (Δ) U K₂)).map (pullClass (Δ) U.toSubgroup K₂) ≤
      twistedDepth r.factor.incl GeneralLinearGroup.det (principalGL O m) K₂ := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro g ⟨χ,hχ⟩
  obtain ⟨j,hj⟩ := LocalNormMap.split r
  change g ∘ DoubleCoset.mk (Δ) U.toSubgroup ∈
    twistedDepth r.factor.incl GeneralLinearGroup.det (principalGL O m) K₂
  refine depth_character ?_ (χ.comp ((atOnePlace r.v).comp j)) ?_
  · have he : g ∘ DoubleCoset.mk (Δ) U.toSubgroup = fun x => (χ ((N).ν x)).val := funext hχ
    rw [he]
    exact (hχ.locally_constant.comp_continuous (N).continuous).comp Units.val
  intro a
  have eq : component r.v ((N).ν (r.factor.incl a)) = j (GeneralLinearGroup.det a) := by
    rw [(N).at_place,← hj]
    exact congrArg ((N).n r.v) ((L.factor r.v).left (r.chart a))
  funext x
  change g (DoubleCoset.mk (Δ) U.toSubgroup (x*r.factor.incl a)) =
    (χ (atOnePlace r.v (j (GeneralLinearGroup.det a)))).val * g (DoubleCoset.mk (Δ) U.toSubgroup x)
  have sup : Supported r.v ((N).ν (r.factor.incl a)) := (N).support r.v _
  rw [← eq,atOnePlace_eq _ sup,hχ,hχ,map_mul,map_mul,Units.val_mul,mul_comm]

end
end ACSP.LocalGroups
