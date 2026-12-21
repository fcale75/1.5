import ACSP.CoefficientInvariants

/-! # Untwisted local zeta comparison for one matrix coefficient

The local input uses the usual conductor, without a projective
ramification test. It is needed only on infinite-dimensional forms.
-/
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

def CuspidalZeta (r : L.Place Dˣ) [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → Nonempty (Occurrence (G) σ) → Smooth σ → Admissible σ →
    (∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤) →
    (∀ u, ∃ c : K₂ˣ, ∀ x, σ (P.scalar u) x = c.val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      2 < Module.finrank K₂ E → copies r.factor σ τ = ⊤ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)) (q : N.primes V r.v r.v),
          (∃ x ∈ fixedSpace σ V.toSubgroup, x ≠ 0) →
          (R).inertia q.val ≤ ρ.ker ∧ ∀ y ∈ fixedSpace σ V.toSubgroup,
            ∑ g ∈ (Norms.operator cv q).S, σ g y = (ρ ((R).frob q.val)).val.trace • y) ∧
        (∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)) (q : N.primes V r.v r.v),
          ∀ y ∈ fixedSpace σ V.toSubgroup,
            σ (P.scalar (N.ν (Norms.operator cv q).element)) y =
              (CentralTwist.centralChar ρ ((R).frob q.val)).val • y) ∧
        ∃ (s m : ℕ) (x : E) (l : E →ₗ[K₂] K₂),
          LocalInertia.Swan (ρ.comp ((R).decomposition r.v)) s ∧ m ≤ 2 ∧
          l x ≠ 0 ∧ ZetaEquation C m s (fun g => l (τ g x))

variable [StarRing D] [IsUltrametricDist D] [ProperSpace D]
    [alg : Algebra (r.v.adicCompletion F) D] (C : QuaternionModel (r.v.adicCompletion F) D)

theorem CuspidalZeta.wild (norm : ∀ x, ‖x‖ = C.absolute x)
    (forms : CuspidalZeta P r C) : CuspidalWild P r := by
  intro X add mod σ inf occ sm ad irr char E addE modE fin τ sn simple large span
  obtain ⟨ρ,ct,good,scalar,s,m,x,l,sw,dim,nz,eq⟩ :=
    forms σ inf occ sm ad irr char τ sn simple large span
  refine ⟨ρ,ct,good,scalar,fun tame => ?_⟩
  have zero : s = 0 := sw.zero _ fun g hg =>
    MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (tame ⟨g,hg,rfl⟩))
  subst s
  obtain ⟨y,ny,fix⟩ := eq.tame_fixed C norm sn nz dim
  exact no_principal_fixed C norm simple large N y ny (fun d hd _ => fix d hd)

end
end ACSP.LocalGroups
