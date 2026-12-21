import ACSP.SymmetryDirection

/-! # The Hecke sum does not depend on the splitting -/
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

theorem Standard.same_operator {n : L.G v →* (v.adicCompletion F)ˣ}
    (M T : Standard L v n) (odd : AwayFromTwo v)
    (full : L.Full U v) (cp : IsCompact (U : Set L.H))
    {x : X} (hx : x ∈ fixedSpace σ U.toSubgroup) :
    ∑ g ∈ (full.hecke cp M.direction).S, σ g x =
      ∑ g ∈ (full.hecke cp T.direction).S, σ g x := by
  let op (B : Standard L v n) := full.hecke cp B.direction
  have matchRep (A B : Standard L v n) (d) (hd : d ∈ (op A).S) :
      ∃! y, y ∈ (op B).S ∧ y⁻¹*d ∈ U.toSubgroup := by
    apply (op B).unique
    obtain ⟨k,l,hk,hl,e⟩ := A.same_coset B odd
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_doubleCoset.mp ((op A).inside d hd)
    refine mem_doubleCoset.mpr
      ⟨_,U.mul_mem hu (full.incl k hk),_,U.mul_mem (full.incl l hl) hw,?_⟩
    change u * (L.factor v).incl A.direction * w =
      u * (L.factor v).incl k * (L.factor v).incl B.direction * ((L.factor v).incl l * w)
    rw [e,map_mul,map_mul]
    simp only [mul_assoc]
  have F := matchRep M T
  have H := matchRep T M
  choose i hi using fun d hd => (F d hd).exists
  choose j hj using fun y hy => (H y hy).exists
  have symm {x y : L.H} (h : y⁻¹*x ∈ U.toSubgroup) : x⁻¹*y ∈ U.toSubgroup := by
    simpa using U.toSubgroup.inv_mem h
  apply Finset.sum_bij' i j (fun d hd => (hi d hd).1) (fun y hy => (hj y hy).1)
  · intro d hd
    exact (H _ (hi d hd).1).unique (hj _ _) ⟨hd,symm (hi d hd).2⟩
  · intro y hy
    exact (F _ (hj y hy).1).unique (hi _ _) ⟨hy,symm (hj y hy).2⟩
  intro d hd
  exact (on_cosets hx (hi d hd).2).symm

end
end ACSP.LocalGroups
