import ACSP.DivisionInertialTypes

/-! # Passing from a tame inertial type to a quaternionic form -/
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


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia

variable (T : DivisionTypes r.v D) (e : K₂ ≃+* ℂ)

set_option maxHeartbeats 3600000
theorem TypeAttachment.complex [ProperSpace D] [IsUltrametricDist D]
    (hd : B.definite) (law : B.NormTheorem)
    (attach : TypeAttachment (r := r) J T e) (localTest : TameTypes r.v T) :
    ComplexGalois J.points r e := by
  intro W c χ sm fc rat sc moved
  obtain ⟨_,_,_,f,mem,_,move⟩ := moved
  have nf : f ≠ 0 := by
    rintro rfl
    exact move rfl
  let σ := Shear.restrict (regular L.H ℂ) W c.stable
  let M : Occurrence J.points.diagonal.range σ :=
    ⟨W,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have sn := M.smooth_target
  have ad := M.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U r.v)
  have ir := restrict_simple c.stable c.simple

  let x : W := ⟨f,mem⟩
  have nx : x ≠ 0 := fun e => nf (congrArg Subtype.val e)
  obtain ⟨E,nt,τ,snτ,adτ,irτ,_,fac⟩ := r.exists_factor σ sn ad ir nx
  have : FiniteDimensional ℂ E := division_finite snτ adτ irτ

  have central (u) (z : W) : σ (J.points.scalar u) z = (χ u).val • z :=
    Subtype.ext (funext (sc _ z.property u))
  obtain ⟨ρ,ct,split,η,N,type,finite,wd⟩ :=
    attach W c ad χ sm fc rat central (E := ↥E) τ snτ irτ fac
  refine ⟨dualTwo.comp ρ,dualTwo_continuous ρ ct,?_,?_⟩
  · intro v ne odd
    apply SphericalFrobenius.hecke J odd
    apply NormalizedSatake.frobenius J c sn ad odd
    intro P sat
    exact (split v ne odd P sat).arithmetic (Progression.primes_arithmetic prime_progressions)
  intro tame
  have trivial (w : wild (r.v.adicCompletion F)) :
      η (Subgroup.inclusion wild_inertia w) = 1 := by
    apply MonoidHom.mem_ker.mp
    apply wd.ker_le finite
    exact (dualTwo_one _).mp (MonoidHom.mem_ker.mp (tame ⟨w.val,w.property,rfl⟩))
  obtain ⟨z,nz,fixed⟩ := localTest (E := ↥E) τ snτ irτ η type trivial
  obtain ⟨i,_,left,act,_⟩ := fac.summand
  refine ⟨(i z).val,(i z).property,fun eq => nz (left.injective
    ((Subtype.ext eq : i z = 0).trans (map_zero i).symm)),?_⟩
  intro d hd'
  have eq := (act d z).trans (congrArg i (fixed d hd'))
  exact congrFun (congrArg Subtype.val eq)

end
end ACSP.LocalGroups
