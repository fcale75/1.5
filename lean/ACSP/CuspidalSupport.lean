import ACSP.TameHeckeBasis

/-! # Restoring the Hecke operator at the omitted auxiliary prime -/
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

/-- Given an eigenform away from p outside M, one can select a cuspidal
eigenform outside M for all good places, with the same eigenvalues away
from p. No stability of M under the Hecke action is needed. -/
theorem full_cuspidal_outside {a : N.primes V p r.v → K₂}
    {f : Classes (G) V.toSubgroup → K₂} (hf : f ∈ cuspSpace (r := r) N (G) cv a)
    (M : Submodule K₂ (Y)) (out : f ∉ M) :
    ∃ (u : N.primes V r.v r.v → K₂) (g : Y), g ∈ cuspSpace (r := r) N (G) cv u ∧
      CentralEigen P g ∧ g ∉ M ∧
      (∀ z (b : K₂), translate K₂ (G) V.toSubgroup (P.scalar z) f = b • f →
        translate K₂ (G) V.toSubgroup (P.scalar z) g = b • g) ∧ ∀ q : N.primes V p r.v,
        a q = u ⟨q.val,q.property.split,q.property.odd,q.property.second,
          q.property.second,q.property.full⟩ := by
  classical
  obtain ⟨I,b,t,eig,kind⟩ := cuspidal_basis P cv r
  obtain ⟨i,hi,moved⟩ : ∃ i, b.repr f i ≠ 0 ∧ b i ∉ M := by
    by_contra! h
    exact out (EigenSupport.mem b M h)
  rcases kind i with norm|⟨cusp,cent⟩
  · obtain ⟨χ,hχ⟩ := norm
    have eq : classCoefficient (U := V) (b i) = b.coord i := by
      apply b.ext
      intro j
      rw [Basis.coord_apply,Basis.repr_self]
      by_cases e : i = j
      · subst j
        simp [hχ.coefficient (wholeCoset cv 1)]
      rw [Finsupp.single_eq_of_ne e]
      rcases kind j with ⟨ψ,hψ⟩|⟨hj,_⟩
      · exact hχ.orthogonal cv (squareFactors_range B P.diagonal) hψ (b.injective.ne e)
      exact hj.1 ⟨_,χ,hχ⟩
    have z := hf.1 ⟨_,χ,hχ⟩
    change classCoefficient (U := V) (b i) f = 0 at z
    rw [eq] at z
    exact (hi z).elim
  refine ⟨t i,b i,cusp,cent,moved,?_,fun q => ?_⟩
  · intro z v ev
    have diag (j) : ∃ w : K₂, translate K₂ (G) V.toSubgroup (P.scalar z) (b j) = w • b j := by
      rcases kind j with ⟨ψ,hψ⟩|⟨_,cj⟩
      · refine ⟨(ψ (N.ν (P.scalar z))).val,?_⟩
        have hz : P.scalar z ∈ Subgroup.normalizer (V : Set L.H) :=
          central_normal fun x => (Subgroup.mem_center_iff.mp (P.central ⟨z,rfl⟩) x).symm
        funext u
        rw [← out_eq' u,translate_apply hz,Pi.smul_apply,smul_eq_mul,hψ,hψ,
          map_mul,map_mul,Units.val_mul,mul_comm]
      obtain ⟨w,hw⟩ := cj z
      exact ⟨w.val,hw⟩
    choose w hw using diag
    rw [EigenSupport.coefficient b _ w hw ev hi]
    exact hw i
  let w : N.primes V r.v r.v := ⟨q.val,q.property.split,q.property.odd,
    q.property.second,q.property.second,q.property.full⟩
  exact EigenSupport.coefficient b _ (fun j => t j w) (fun j => eig j w) (hf.2 q) hi

end
end ACSP.LocalGroups
