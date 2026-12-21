import ACSP.SphericalIdele
import ACSP.CuspidalWild

/-! # From the unramified Frobenius polynomial to the two adelic operators -/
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

/-- At a split prime of residue cardinality q, the two arithmetic Frobenius
parameters in unnormalized induction are q α(π) and β(π). -/
def SatakeAt (M : Standard L v (N.n v)) (σ : L.H →* X ≃ₗ[K₂] X)
    (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∃ T : BorelTest (Norms.embedGL (N := N) M) σ,
    let a := (Standard.exists_uniformizer v (F := F)).choose
    (ρ ((R).frob v)).val.charpoly =
      (Polynomial.X - Polynomial.C ((v.asIdeal.absNorm : K₂) * (T.α a).val)) *
      (Polynomial.X - Polynomial.C (T.β a).val)

omit [NumberField F] in
theorem roots_two {k : Type} [Field k] {m : Matrix (Fin 2) (Fin 2) k} {a b : k}
    (eq : m.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
    m.trace = a+b ∧ m.det = a*b := by
  rw [charpoly_fin_two] at eq
  have z := congrArg (Polynomial.eval (0 : k)) eq
  have o := congrArg (Polynomial.eval (1 : k)) eq
  simp at z o
  exact ⟨by linear_combination z - o,z⟩

open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

theorem SatakeAt.operators (cv : IsCompact (V : Set L.H)) (q : Z.norms.primes V p p)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (h : SatakeAt (N := Z.norms) q.property.split.some σ ρ)
    {y : X} (hy : y ∈ fixedSpace σ V.toSubgroup) :
    (∑ g ∈ (Norms.operator cv q).S, σ g y = (ρ ((R).frob q.val)).val.trace • y) ∧
    σ (J.points.scalar (Z.norms.ν (Norms.operator cv q).element)) y =
      (CentralTwist.centralChar ρ ((R).frob q.val)).val • y := by
  obtain ⟨T,e⟩ := h
  obtain ⟨tr,d⟩ := roots_two e
  constructor
  · rw [tr]
    exact Norms.trace_at_good cv q T irr hy
  let a := (Standard.exists_uniformizer q.val (F := F)).choose
  let M := q.property.split.some
  let i := Norms.embedGL (N := Z.norms) M
  have central (g : L.H) : Commute (i (GeneralLinearGroup.scalar (Fin 2) a)) g := by
    apply central_factor (L.factor q.val)
    intro u
    obtain ⟨w,rfl⟩ := M.chart.surjective u
    exact (central_scalar a w).map M.chart
  have cy := cyclo_frob (R) (Progression.primes_arithmetic prime_progressions) (v := q.val) q.property.odd
  have ne : (q.val.asIdeal.absNorm : K₂) ≠ 0 := cy ▸ (cyclo₂ F ((R).frob q.val)).ne_zero
  rw [J.hecke_scalar cv q,scalar_formula i T irr a central,CentralTwist.centralChar,
    MonoidHom.div_apply,Units.val_div_eq_div_val,MonoidHom.comp_apply,
    GeneralLinearGroup.val_det_apply,cy,d,mul_assoc,mul_div_cancel_left₀ _ ne]

end
end ACSP.LocalGroups
