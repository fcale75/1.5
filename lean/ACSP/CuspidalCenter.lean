import ACSP.TameClassTest
import ACSP.NormKernelTwist

/-! # Choosing a central eigenform outside a given subspace

This choice will let us detect a nonzero difference under a norm-one unit
without assuming multiplicity one or uniqueness of an attached representation. -/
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

def CentralEigen {V : OpenSubgroup L.H} (f : Classes (G) V.toSubgroup → K₂) : Prop :=
  ∀ u, ∃ b : K₂ˣ, translate K₂ (G) V.toSubgroup (P.scalar u) f = b.val • f

variable [Fintype (Classes P.diagonal.range V.toSubgroup)]
    (cv : IsCompact (V : Set L.H))

theorem central_outside (sq : SquareFactors (G)) {a : N.primes V p r.v → K₂}
    (M : Submodule K₂ (Y)) (h : ¬ cuspSpace N (G) cv a ≤ M) :
    ∃ f ∈ cuspSpace N (G) cv a, CentralEigen P f ∧ f ∉ M := by
  have cent (u) (x : L.H) : Commute (P.scalar u) x :=
    (Subgroup.mem_center_iff.mp (P.central ⟨u,rfl⟩) x).symm
  have normal (u) : P.scalar u ∈ Subgroup.normalizer (V : Set L.H) :=
    central_normal (cent u)
  let π := localAction (G) K₂ (j := P.scalar) normal
  have : Finite π.range := finite_action _
  have st : Stable π (cuspSpace N (G) cv a) := by
    intro u f hf
    refine ⟨hf.1.translated cv sq (normal u),fun q => ?_⟩
    let T := Norms.operator cv q
    change hecke K₂ (G) V.toSubgroup T.S (translate K₂ (G) V.toSubgroup (P.scalar u) f) =
      a q • translate K₂ (G) V.toSubgroup (P.scalar u) f
    rw [commute_class T.representatives (normal u) (fun d _ => (cent u d).eq.symm) f]
    rw [← map_smul,hf.2]
  by_contra hn
  apply h
  apply finite_constituents st
  intro W sub stable irr
  by_cases ne : W = ⊥
  · exact ne.le.trans bot_le
  intro f hf
  by_contra out
  refine hn ⟨f,sub hf,fun u => ?_,out⟩
  have comm (v) (x : Y) (_ : x ∈ W) : π u (π v x) = π v (π u x) := by
    rw [← LinearEquiv.mul_apply,← map_mul,mul_comm,map_mul,LinearEquiv.mul_apply]
  obtain ⟨b,hb⟩ := scalar_on_submodule stable irr ne u comm
  exact ⟨b,hb f hf⟩

end
end ACSP.LocalGroups
