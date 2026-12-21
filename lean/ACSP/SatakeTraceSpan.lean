import ACSP.FixedVectorSatake
import ACSP.IntegralModelReduction

/-! # One finite-dimensional 2-adic space contains almost all Satake traces -/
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


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable {X : Type} [AddCommGroup X] [Module ℂ X] {σ : L.H →* X ≃ₗ[ℂ] X}
    {e : K₂ ≃+* ℂ} {ρ π : Galois F →* GL (Fin 2) K₂}



variable {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent J.points.diagonal.range W)
local notation "σ₀" => Shear.restrict (regular L.H ℂ) W c.stable

set_option maxHeartbeats 2500000 in
theorem NormalizedSatake.finite_trace_span (e : K₂ ≃+* ℂ) (p : Pl)
    (hd : B.definite) (law : B.NormTheorem) (ad : Admissible (σ₀)) :
    ∃ E : Submodule ℚ_[2] K₂, FiniteDimensional ℚ_[2] E ∧
      ∀ᶠ v in cofinite, ∀ P, NormalizedSatake Z.norms (σ₀) v P → e.symm (-P.coeff 1) ∈ E := by
  have := nontrivial_constituent c
  obtain ⟨x,nx⟩ := exists_ne (0 : W)
  have nz : x.val ≠ 0 := fun h => nx (Subtype.ext h)
  obtain ⟨z,hz⟩ := Function.ne_iff.mp nz
  change x.val z ≠ 0 at hz
  let box : L.Box := ⟨L.K,fun w => isCompact_iff_compactSpace.mpr (L.compact w),
    Eventually.of_forall (fun _ => rfl)⟩
  let _ : MulAction L.H W := MulAction.compHom W (σ₀)
  let H : OpenSubgroup L.H := ⟨MulAction.stabilizer L.H x,
    ((smooth_constituent c) x).isOpen_fiber x⟩
  let V := box.level ⊓ H
  have fix : x ∈ fixedSpace (σ₀) V.toSubgroup := fun _ h => h.2
  have cp : IsCompact (V : Set L.H) :=
    box.level_compact.of_isClosed_subset V.isClosed (fun _ h => h.1)
  have := J.points.finite_at_level J.compact_normOne hd law V p
  let Γ := J.points.diagonal.range
  let f (a : Classes Γ V.toSubgroup) := e.symm (x.val a.out / x.val z)
  let E := Submodule.span ℚ_[2] (Set.range f)
  have obtainVal (a : L.H) : e.symm (x.val a / x.val z) ∈ E := by
    apply Submodule.subset_span
    refine ⟨DoubleCoset.mk Γ V.toSubgroup a,?_⟩
    obtain ⟨γ,hγ,u,hu,eq⟩ := mk_out_eq_mul Γ V.toSubgroup a
    have h : x.val (a*u) = x.val a := congrArg (fun y : W => y.val a) (fix u hu)
    unfold f
    rw [eq,mul_assoc,c.left _ x.property γ hγ,h]
  refine ⟨E,FiniteDimensional.span_of_finite _ (Set.finite_range f),?_⟩
  filter_upwards [Norms.good_cofinite (N := Z.norms) Z.ordinary cp p p] with v hv
  intro P sat
  let q : Z.norms.primes V p p := ⟨v,hv⟩
  have eq := NormalizedSatake.on_fixed J (smooth_constituent c) ad
    (restrict_simple c.stable c.simple) cp q nx fix sat
  let l := (LinearMap.proj z).comp W.subtype
  have val := congrArg l eq
  rw [map_sum,map_smul] at val
  change ∑ g ∈ (Norms.operator cp q).S, x.val (z*g) = (-P.coeff 1) * x.val z at val
  rw [← (div_eq_iff hz).mpr val,Finset.sum_div,map_sum]
  exact Submodule.sum_mem E (fun g _ => obtainVal _)

end
end ACSP.LocalGroups
