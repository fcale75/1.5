import ACSP.DualInertiaDimensions
import ACSP.CuspidalConductor

/-! # Duality preserves the Swan and Artin exponents -/
namespace ACSP.LocalInertia
open Matrix Module
open scoped commutatorElement
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k] [CharZero k]
local notation "G" => Gal(AlgebraicClosure K/K)
variable (τ : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k)

omit [CharZero k] in
theorem Swan.torsion_on_wild {s : ℕ} (h : Swan τ s) :
    ∀ g ∈ wild K, IsOfFinOrder (τ g) := by
  obtain ⟨E,π,m,fd,gal,_,_,_,_,fac,_⟩ := h
  exact fun g hg => wild_torsion E (τ.comp (wild K).subtype)
    (fun a => fac _ a.property) ⟨g,hg⟩

theorem Swan.dual {s : ℕ} (h : Swan τ s) : Swan (dualTwo.comp τ) s := by
  have ht := h.torsion_on_wild τ
  obtain ⟨E,π,m,fd,gal,p,pos,lt,mx,fac,stop,nz,eq⟩ := h
  refine ⟨E,π,m,fd,gal,p,pos,lt,mx,
    fun g hg e => (dualTwo_one _).mpr (fac g hg e),stop,nz,eq.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [dual_fixedColumns_dim τ ht
    (show lowerWild E π i ⊆ inertia K from fun _ hg => wild_inertia hg.1)]

end
end ACSP.LocalInertia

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



open LocalInertia

theorem ArtinAt.dual {v : Pl} {ρ : Galois F →* GL (Fin 2) K₂} {a : ℕ}
    (h : ArtinAt v ρ a) : ArtinAt v (dualTwo.comp ρ) a := by
  obtain ⟨s,sw,eq⟩ := h
  refine ⟨s,sw.dual _,eq.trans ?_⟩
  rw [← dual_fixedColumns_dim _ (sw.torsion_on_wild _) (Set.Subset.refl _)]
  rfl

end
end ACSP.LocalGroups
