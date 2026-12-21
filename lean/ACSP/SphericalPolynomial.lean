import ACSP.SphericalFrobenius
import ACSP.SphericalUnramified

/-! # Independence of the two Satake parameters as an unordered pair -/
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
variable (P : Points B N)
local notation "G" => P.diagonal.range


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}

theorem good_polynomial (cv : IsCompact (V : Set L.H))
    (q : N.primes V p p) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {x : X} (hx : x ∈ fixedSpace σ V.toSubgroup) (nx : x ≠ 0)
    (T U : BorelTest (Norms.embedGL (N := N) q.property.split.some) σ) :
    let a := (Standard.exists_uniformizer q.val (F := F)).choose
    let Q : K₂ := q.val.asIdeal.absNorm
    (Polynomial.X - Polynomial.C (Q * (T.α a).val)) * (Polynomial.X - Polynomial.C (T.β a).val) =
    (Polynomial.X - Polynomial.C (Q * (U.α a).val)) * (Polynomial.X - Polynomial.C (U.β a).val) := by
  let a := (Standard.exists_uniformizer q.val (F := F)).choose
  let M := q.property.split.some
  let i := Norms.embedGL (N := N) M
  have central (g : L.H) : Commute (i (GeneralLinearGroup.scalar (Fin 2) a)) g := by
    apply central_factor (L.factor q.val)
    intro u
    obtain ⟨w,rfl⟩ := M.chart.surjective u
    exact (central_scalar a w).map M.chart
  have tr := smul_left_injective K₂ nx ((Norms.trace_at_good cv q T irr hx).symm.trans
    (Norms.trace_at_good cv q U irr hx))
  have prod := smul_left_injective K₂ nx ((scalar_formula i T irr a central x).symm.trans
    (scalar_formula i U irr a central x))
  have form (a b : K₂) :
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
        Polynomial.X^2 - Polynomial.C (a+b)*Polynomial.X + Polynomial.C (a*b) := by
    rw [map_add,map_mul]
    ring
  dsimp only
  rw [form,form,tr,mul_assoc _ (T.α a).val (T.β a).val,
    mul_assoc _ (U.α a).val (U.β a).val,prod]

end
end ACSP.LocalGroups
