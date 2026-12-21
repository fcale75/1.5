import ACSP.SplitFactorAttachment

/-! # Passing from irreducible representations to arbitrary simultaneous eigenforms

If the form fails the twisted fixed vector condition, choose a component
where it fails. This component is infinite dimensional because every norm
character satisfies the condition. Its Galois representation cannot have
scalar wild inertia. If the form satisfies the condition, any infinite
component suffices. No comparison between attachments is needed.
-/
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

open Sp.Line OddDivision QuadraticForms ClassSet.Neighbor Arithmetic.FiniteIsometries
variable {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])
    {K : Type} [Field K] [TopologicalSpace K] (r : Split Z.norms K) (O : Subring K) (m : ℕ)
local notation "T₀" => twistedDepth r.factor.incl GeneralLinearGroup.det (principalGL O m) K₂

set_option maxHeartbeats 1200000 in
theorem SplitFactorGalois.cuspidal (hd : B.definite) (law : B.NormTheorem)
    (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) (forms : SplitFactorGalois J e s r O m) :
    s.CuspidalAt (Rec) (Δ) r.toPlace GeneralLinearGroup.det (principalGL O m) := by
  intro U cp full fin
  refine ⟨1,?_⟩
  intro f nz ort a eig
  let D : ClassData (Δ) := ⟨squareFactors_range B J.points.diagonal,
    fun V => J.points.finite_at_level J.compact_normOne hd law V r.v,U,cp⟩
  by_cases ok : pullClass (Δ) U.toSubgroup K₂ f ∈ T₀
  · obtain ⟨q,inf⟩ := infinite_component J D e hd law cp ort nz
    obtain ⟨ρ,ct,unr,eq,_⟩ :=
      SplitFactorGalois.component J D e q s r O m inf cp full a eig odd forms
    exact ⟨ρ,ct,unr,eq,matching_of_scalar (fun _ => ok)⟩
  have ex : ∃ q : SimpleQuotient (C₀) (pullClass (Δ) U.toSubgroup K₂ f),
      ∃ y, componentMap D e U.isOpen q y ∉ T₀ := by
    by_contra! all
    exact ok (all_components (f := f) D e U.isOpen (T₀) all)
  obtain ⟨q,y,bad⟩ := ex
  have inf : ¬ FiniteDimensional K₂ (cyclic (C₀) (pullClass (Δ) U.toSubgroup K₂ f) ⧸ q.N) :=
    fun h => bad (norm_twisted J r O m (finite_norm_component J D e q hd law h y))
  obtain ⟨ρ,ct,unr,eq,depth⟩ :=
    SplitFactorGalois.component J D e q s r O m inf cp full a eig odd forms
  exact ⟨ρ,ct,unr,eq,matching_of_scalar (fun h => (bad (depth h y)).elim)⟩

end
end ACSP.LocalGroups
