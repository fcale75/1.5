import ACSP.NormCoefficient

/-!
# Orthogonality of distinct norm characters

Use the double coset of an arbitrary adele. A nonzero coefficient
forces the two characters to agree on its norm. This argument uses
neither density of Frobenius elements nor a multiplicity one theorem.
-/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {K : Type} [Field K] [CharZero K] [Fintype (Classes Γ U.toSubgroup)]
    {χ : 𝔸ᶠ[F]ˣ →* Kˣ} {f : Classes Γ U.toSubgroup → K}

def wholeCoset (cp : IsCompact (U : Set L.H)) (a : L.H) : HeckePlace U.toSubgroup where
  L := L.H
  v := ⟨MonoidHom.id _,MonoidHom.id _,fun _ => rfl,fun x y hy => by
    change y = 1 at hy
    rw [hy]
    exact Commute.one_right _⟩
  a := a
  level _ h := h
  compact := cp
  op := U.isOpen

variable (cp : IsCompact (U : Set L.H)) (sq : SquareFactors Γ)

include cp sq in
theorem NormForm.orthogonal {g : Classes Γ U.toSubgroup → K} {ψ : 𝔸ᶠ[F]ˣ →* Kˣ}
    (hf : NormForm N χ f) (hg : NormForm N ψ g) (different : f ≠ g) :
    classCoefficient (U := U) f g = 0 := by
  by_contra ne
  apply different
  funext c
  rw [← out_eq' c,hf,hg]
  let q := wholeCoset cp c.out
  have e := hf.coefficient_hecke q sq g
  rw [hg.eigen_at,map_smul,smul_eq_mul] at e
  have d : (q.S.card : K) ≠ 0 := Nat.cast_ne_zero.mpr q.positive.ne'
  exact (mul_left_cancel₀ d (mul_right_cancel₀ ne e)).symm

def normForms (N : Norms (F := F) L) (Γ : Subgroup L.H) (U : OpenSubgroup L.H)
    (K : Type) [Field K] : Set (Classes Γ U.toSubgroup → K) :=
  {f | ∃ χ, NormForm N χ f}

namespace Norms
variable (N : Norms (F := F) L) (K : Type) [Field K] [CharZero K]

include sq cp in
theorem independent :
    LinearIndependent K (fun i : normForms N Γ U K => i.val) := by
  rw [linearIndependent_iff']
  intro s c sum i hi
  obtain ⟨χ,h⟩ := i.property
  have e := congrArg (classCoefficient (U := U) i.val) sum
  rw [map_zero,map_sum,Finset.sum_eq_single_of_mem i hi] at e
  · rwa [map_smul,h.coefficient (wholeCoset cp 1),smul_eq_mul,mul_one] at e
  intro j _ ne
  obtain ⟨ψ,k⟩ := j.property
  rw [map_smul,h.orthogonal cp sq k (fun e => ne (Subtype.ext e.symm)),smul_zero]

end Norms
end
end ACSP.LocalGroups
