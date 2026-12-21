import ACSP.DivisionExponentUnique
import ACSP.CuspidalPolynomial
import ACSP.SwanAtOdd

/-! # Local conductor compatibility at the odd division place -/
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



/-- The usual Artin exponent, with the inertia codimension computed
on the 2-adic representation, including any unipotent action. -/
def ArtinAt (v : Pl) (ρ : Galois F →* GL (Fin 2) K₂) (a : ℕ) : Prop :=
  let T := ρ.comp ((R).decomposition v)
  ∃ s : ℕ, LocalInertia.Swan T s ∧
    a = 2 - Module.finrank K₂ (LocalInertia.fixedColumns T
      (LocalInertia.inertia (v.adicCompletion F))) + s

theorem ArtinAt.tame {v : HeightOneSpectrum (𝓞 F)}
    {ρ : Galois F →* GL (Fin 2) K₂} {a : ℕ} (ha : ArtinAt v ρ a)
    (tame : (R).wild v ≤ ρ.ker) : a ≤ 2 := by
  obtain ⟨s,sw,eq⟩ := ha
  have zero : s = 0 := sw.zero _ fun g hg =>
    MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (tame ⟨g,hg,rfl⟩))
  omega

def CuspidalConductor (r : L.Place Dˣ) [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → Nonempty (Occurrence (G) σ) →
    ∀ (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤),
    (∀ u, ∃ c : K₂ˣ, ∀ x, σ (P.scalar u) x = c.val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → copies r.factor σ τ = ⊤ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ (v : Pl) (ne : v ≠ r.v) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
          (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x),
          (R).inertia v ≤ ρ.ker ∧ (ρ ((R).frob v)).val.charpoly =
            satakePolynomial (N := N) sm ad irr ne odd h sp) ∧
        ∀ a, FourierExponent C τ a → ArtinAt r.v ρ a


variable [StarRing D] [IsUltrametricDist D] [ProperSpace D]
    [alg : Algebra (r.v.adicCompletion F) D] (C : QuaternionModel (r.v.adicCompletion F) D)

theorem CuspidalConductor.polynomial (norm : ∀ x, ‖x‖ = C.absolute x)
    (odd : AwayFromTwo r.v) (forms : CuspidalConductor P r C) : CuspidalPolynomial P r := by
  intro X add mod σ inf occurs sm ad irr char E addE modE finE τ sn simple large span
  obtain ⟨ρ,ct,good,compat⟩ := forms σ inf occurs sm ad irr char τ sn simple large span
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans (by decide : 0 < 2) large)
  have move : ∃ u ∈ principalUnits D, τ u ≠ 1 := by
    by_contra! no
    obtain ⟨x,nx⟩ := exists_ne (0 : E)
    exact no_principal_fixed C norm simple large N x nx (fun d hd _ => by rw [no d hd]; rfl)
  obtain ⟨⟨a,ha,_⟩,bound⟩ := unique_fourier_exponent C norm simple odd sn move
  exact ⟨ρ,ct,good,fun tame => (bound a ha).not_ge ((compat a ha).tame tame)⟩

end
end ACSP.LocalGroups
