import ACSP.PrincipalConstituent

/-! # Central eigenvalues are unchanged in the local cyclic span -/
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
local notation "Y" => Classes (G) V.toSubgroup → K₂

open Picard ClassSet.CentralTwist

variable (div : DivisionLevel r.factor V.toSubgroup)
local notation "π" => localAction (G) K₂ div.normalizes

theorem cyclic_scalar {f y : Y} (hy : y ∈ cyclic π f)
    (u : (FiniteAdeleRing (𝓞 F) F)ˣ) (b : K₂)
    (eq : translate K₂ (G) V.toSubgroup (P.scalar u) f = b • f) :
    translate K₂ (G) V.toSubgroup (P.scalar u) y = b • y := by
  have cent (x : L.H) : Commute (P.scalar u) x :=
    (Subgroup.mem_center_iff.mp (P.central ⟨u,rfl⟩) x).symm
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,rfl⟩ := h
    rw [← map_smul,← eq]
    change translate _ _ _ _ (translate _ _ _ _ f) = translate _ _ _ _ (translate _ _ _ _ f)
    funext c
    rw [← DoubleCoset.out_eq' c,translate_apply (central_normal cent),translate_apply (div.normalizes g),
      translate_apply (div.normalizes g),translate_apply (central_normal cent),mul_assoc,mul_assoc,
      (cent _).eq]
  | zero => rw [map_zero,smul_zero]
  | add a b _ _ ha hb => rw [map_add,ha,hb,smul_add]
  | smul a y _ h => rw [map_smul,h,smul_comm]

theorem central_cyclic {f y : Y} (hy : y ∈ cyclic π f) (hf : CentralEigen P f) :
    CentralEigen P y := by
  intro u
  obtain ⟨b,hb⟩ := hf u
  exact ⟨b,cyclic_scalar P div hy u b.val hb⟩

theorem matches_cyclic {f y : Y} (hy : y ∈ cyclic π f) (ny : y ≠ 0)
    (hf : CentralEigen P f) (cv : IsCompact (V : Set L.H))
    {ρ : Galois F →* GL (Fin 2) K₂} (matchY : MatchesCenter P r.v r.v cv y ρ) :
    MatchesCenter P r.v r.v cv f ρ := by
  filter_upwards [matchY] with q h
  refine ⟨h.1,fun good => ?_⟩
  let u := N.ν (Norms.operator cv (⟨q,good⟩ : N.primes V r.v r.v)).element
  obtain ⟨b,hb⟩ := hf u
  have e := (cyclic_scalar P div hy u b.val hb).symm.trans (h.2 good)
  exact hb.trans (congrArg (· • f) (smul_left_injective K₂ ny e))

end
end ACSP.LocalGroups
