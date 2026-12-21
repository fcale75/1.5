import ACSP.SatakeWildComparison
import ACSP.QuaternionicConstituents

/-! # Recovering ramification, trace and determinant from a complex constituent -/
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

variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {τ : L.H →* X ≃ₗ[K₂] X} {ι : K₂ ≃+* ℂ}
    {ρ : Galois F →* GL (Fin 2) K₂}
    (M : Realization J.points.diagonal.range τ ι)
    (sm : Smooth τ) (ad : Admissible τ) (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)
    (inf : ¬ FiniteDimensional K₂ X)
abbrev realizedComplex := Shear.restrict (regular L.H ℂ) M.space (M.constituent inf ir).stable

include sm ad in
theorem SatakeAttachment.realized (hd : B.definite) (law : B.NormTheorem)
    (sat : SatakeAttachment Z.norms p (realizedComplex J M ir inf) ι ρ) (v : Pl) (ne : v ≠ p) (odd : AwayFromTwo v) :
    SphericalComparison Z.norms τ ρ v := by
  let c := M.constituent inf ir
  let O : Occurrence J.points.diagonal.range (realizedComplex J M ir inf) :=
    ⟨M.space,c.stable,c.left,c.smooth,LinearMap.id,Function.surjective_id,fun _ _ => rfl⟩
  have adm := O.admissible (fun U => J.points.finite_at_level J.compact_normOne hd law U p)
  have fr := NormalizedSatake.frobenius J c (smooth_constituent c) adm odd (sat.2 v ne odd)
  exact (single_spherical_iff J sm ad ir ne odd).mp
    (ComplexHecke.spherical M sm ad ir ne odd (SphericalFrobenius.hecke J odd fr))

include sm ad in
theorem SatakeAttachment.scalar_level (hd : B.definite) (law : B.NormTheorem)
    (sat : SatakeAttachment Z.norms p (realizedComplex J M ir inf) ι ρ)
    (cp : IsCompact (U : Set L.H)) (q : Z.norms.primes U p p)
    {x : X} (nx : x ≠ 0) (fx : x ∈ fixedSpace τ U.toSubgroup)
    (sc : ∀ u, τ (J.points.scalar u) x = x) :
    (R).inertia q.val ≤ ρ.ker ∧
    (∑ g ∈ (Norms.operator cp q).S, τ g x = (ρ ((R).frob q.val)).val.trace • x) ∧
    (ρ ((R).frob q.val)).val.det = (q.val.asIdeal.absNorm : K₂) := by
  have h := SatakeAttachment.realized J M sm ad ir inf hd law sat q.val
    q.property.first q.property.odd
  have sp : ∃ y, y ≠ 0 ∧ ∀ g ∈ L.K q.val, τ ((L.factor q.val).incl g) y = y :=
    ⟨x,nx,fun g hg => fx _ (q.property.full.incl g hg)⟩
  obtain ⟨tr,ce⟩ := SphericalComparison.operators J sm ad ir cp q h fx nx
  refine ⟨(SphericalComparison.polynomial sm ad ir q.property.first q.property.odd
    q.property.split sp h).1,tr,?_⟩
  rw [MonoidHom.comp_apply,sc] at ce
  have eq : (CentralTwist.centralChar ρ ((R).frob q.val)).val = 1 :=
    smul_left_injective K₂ nx (by simpa using ce.symm)
  have cy := cyclo_frob (R) (Progression.primes_arithmetic prime_progressions) (v := q.val) q.property.odd
  rw [CentralTwist.centralChar,MonoidHom.div_apply,Units.val_div_eq_div_val,
    MonoidHom.comp_apply,GeneralLinearGroup.val_det_apply] at eq
  exact (div_eq_one_iff_eq ((cyclo₂ F ((R).frob q.val)).ne_zero)).mp eq |>.trans cy

end
end ACSP.LocalGroups
