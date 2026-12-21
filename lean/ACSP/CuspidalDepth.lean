import ACSP.InfiniteAtDivision

/-! # Galois attachment in the infinite-dimensional case

Use local-global compatibility and preservation of depth only when
a determinant twist of the Galois representation is tame at r.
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

def CuspidalDepth (r : L.Place Dˣ) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module K₂ X] (σ : L.H →* X ≃ₗ[K₂] X),
    (¬ FiniteDimensional K₂ X) → Nonempty (Occurrence (G) σ) → Smooth σ → Admissible σ →
    (∀ Z, Stable σ Z → Z ≠ ⊥ → Z = ⊤) →
    (∀ u, ∃ c : K₂ˣ, ∀ x, σ (P.scalar u) x = c.val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module K₂ E] [FiniteDimensional K₂ E]
      (τ : Dˣ →* E ≃ₗ[K₂] E), Smooth τ →
      (∀ Z, Stable τ Z → Z ≠ ⊥ → Z = ⊤) →
      copies r.factor σ τ = ⊤ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H)) (q : N.primes V r.v r.v),
          (∃ x ∈ fixedSpace σ V.toSubgroup, x ≠ 0) →
          (R).inertia q.val ≤ ρ.ker ∧ ∀ y ∈ fixedSpace σ V.toSubgroup,
            ∑ g ∈ (Norms.operator cv q).S, σ g y = (ρ ((R).frob q.val)).val.trace • y) ∧
        ∀ j : ℕ, (R).wild r.v ≤ (FiniteIdeles.CentralTwist.twist ρ j).ker →
          ∃ χ : (r.v.adicCompletion F)ˣ →* K₂ˣ, IsLocallyConstant χ ∧
            ∃ y : E, y ≠ 0 ∧ ∀ d ∈ principalUnits D,
              (χ (r.localNorm N d)).val • τ d y = y

open Arithmetic
variable [StarRing D] [IsUltrametricDist D] [ProperSpace D]
    [alg : Algebra (r.v.adicCompletion F) D] (C : QuaternionModel (r.v.adicCompletion F) D)
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

set_option maxHeartbeats 2000000 in
theorem CuspidalDepth.automorphic (norm : ∀ x, ‖x‖ = C.absolute x)
    (hd : B.definite) (law : B.NormTheorem)
    {p : ℕ} (prime : p.Prime) (odd : Odd p) (over : (p : 𝓞 F) ∈ r.v.asIdeal)
    (forms : CuspidalDepth J.points r) : AutomorphicGalois J.points r := by
  intro X add mod σ nt occurs sm ad irr char E addE modE finE τ sn simple large span
  obtain ⟨M⟩ := occurs
  have inf := infinite_at_division C norm simple large J hd law M span
  obtain ⟨ρ,ct,good,depth⟩ := forms σ inf ⟨M⟩ sm ad irr char τ sn simple span
  refine ⟨ρ,ct,good,?_⟩
  intro scalar
  obtain ⟨j,_,tame⟩ := FiniteIdeles.CentralTwist.tame_twist ρ prime odd over ct scalar
  obtain ⟨χ,_,y,ny,fix⟩ := depth j tame
  apply no_principal_fixed C norm simple large Z.norms y ny
  intro d hd nd
  have h := fix d hd
  rwa [nd,map_one,Units.val_one,one_smul] at h

end
end ACSP.LocalGroups
