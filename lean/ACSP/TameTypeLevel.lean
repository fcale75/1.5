import ACSP.DivisionInertialTypes

/-! # Why preservation of depth suffices for the tame case

If some principal unit acts nontrivially, choose one closest to 1
among those which do. Its exponent gives positive normalized level.
A parameter of that depth cannot be tame. -/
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


variable {v : HeightOneSpectrum (𝓞 F)} [IsUltrametricDist D] {T : DivisionTypes v D}

def PreservesTypeLevel (v : Pl) (T : DivisionTypes v D) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
    ∀ η, T τ η → ∀ j : ℕ, 0 < j → IsLeast (radicalLevels τ) j →
      WildUpperBreak (η.comp (Subgroup.inclusion wild_inertia)) ((j:ℚ)/2)

theorem PreservesTypeLevel.tame [ProperSpace D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) (norm : ∀ x : D, ‖x‖ = C.absolute x)
    (law : PreservesTypeLevel v T) : TameTypes v T := by
  intro E _ _ _ _ τ sm ir η h fixed
  obtain ⟨z,nz⟩ := exists_ne (0:E)
  refine ⟨z,nz,?_⟩
  intro u hu
  by_contra move
  have ne : τ u ≠ 1 := fun eq => move (by rw [eq]; rfl)
  obtain ⟨d,last⟩ := last_unit sm ⟨u,hu,ne⟩
  obtain ⟨n,pos,level⟩ := last_exponent C norm last
  obtain ⟨j,least,e⟩ := (normalized_level_iff C norm τ _).mp (last_depth C norm ir last level)
  have hj : 0 < j := by
    have : (0:ℚ) < j/2 := e ▸ (by positivity : (0:ℚ) < n/2)
    exact Nat.pos_of_ne_zero (fun eq => by rw [eq] at this; norm_num at this)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨w,_,bad⟩,_⟩ := law τ sm ir η h j hj least
  exact bad (fixed w)

end
end ACSP.LocalGroups
