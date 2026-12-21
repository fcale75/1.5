import ACSP.OrdinaryCuspidal
import ACSP.EigenSupport

/-! # Hecke eigenvectors for the division comparison

A basis can be chosen from norm characters and cuspidal eigenforms with
central character. We allow the eigenvalues of the two kinds to coincide. -/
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
open QuadraticForms ClassSet.CentralTwist FiniteIdeles.CentralTwist Weil
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range
local notation "Y" => Classes (G) V.toSubgroup → K₂
open Module
variable [Fintype (Classes P.diagonal.range V.toSubgroup)]
    (cv : IsCompact (V : Set L.H))

theorem cuspidal_basis (r : L.Place Dˣ) :
    ∃ (I : Type) (b : Basis I K₂ (Y)) (a : I → N.primes V r.v r.v → K₂),
      (∀ i q, hecke K₂ (G) V.toSubgroup (Norms.operator cv q).S (b i) = a i q • b i) ∧
      ∀ i, b i ∈ normForms N (G) V K₂ ∨
        (b i ∈ cuspSpace (r := r) N (G) cv (a i) ∧ CentralEigen P (b i)) := by
  let W := {f : Y | ∃ a : N.primes V r.v r.v → K₂,
    (∀ q, hecke K₂ (G) V.toSubgroup (Norms.operator cv q).S f = a q • f) ∧
    (f ∈ normForms N (G) V K₂ ∨ (f ∈ cuspSpace (r := r) N (G) cv a ∧ CentralEigen P f))}
  have sq := squareFactors_range B P.diagonal
  have span : Submodule.span K₂ W = ⊤ := by
    apply Norms.separate (N := N) (p := r.v) (r := r.v) cv sq
    · intro g hg
      obtain ⟨χ,hχ⟩ := hg
      exact Submodule.subset_span (show g ∈ W from
        ⟨_,fun q => hχ.eigen cv q,Or.inl ⟨χ,hχ⟩⟩)
    intro x _ orth a eig
    have sub : cuspSpace (r := r) N (G) cv a ≤ Submodule.span K₂ W := by
      by_contra no
      obtain ⟨f,hf,central,out⟩ := central_outside P cv sq _ no
      exact out (Submodule.subset_span ⟨a,hf.2,Or.inr ⟨hf,central⟩⟩)
    exact sub ⟨orth,eig⟩
  obtain ⟨I,f,_,sp,ind⟩ := exists_linearIndependent' K₂ (Subtype.val : W → (Y))
  rw [Subtype.range_val,span] at sp
  let b := Basis.mk ind sp.ge
  have mem (i : I) : b i ∈ W := by
    rw [show b i = (f i).val from Basis.mk_apply _ _ _]
    exact (f i).property
  choose a h using mem
  exact ⟨I,b,a,fun i => (h i).1,fun i => (h i).2⟩

end
end ACSP.LocalGroups
