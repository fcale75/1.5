import ACSP.NormReciprocity

/-! # Attaching a representation to each norm character -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {H Z : Type} [Group H] [TopologicalSpace H] [CommGroup Z] [TopologicalSpace Z]
    {r : L.Place H} {ν : H →* Z} {S : Set H} {R : Reciprocity F}
    {cp : IsCompact (U : Set L.H)} {recip : R.wild r.v →* Z}
local notation "K₂" => PadicAlgCl 2

def Attached (N : Norms (F := F) L) (R : Reciprocity F) (p : HeightOneSpectrum (𝓞 F))
    (r : L.Place H) (ν : H →* Z) (S : Set H)
    (cp : IsCompact (U : Set L.H)) (recip : R.wild r.v →* Z)
    (f : Classes Γ U.toSubgroup → K₂) : Prop :=
  ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ a b, Continuous (fun g => (ρ g).val a b)) ∧
    R.inertia p ≤ ρ.ker ∧
    (∀ q : N.primes U p r.v, hecke K₂ Γ U.toSubgroup (Norms.operator cp q).S f =
      (ρ (R.frob q.val)).val.trace • f) ∧
    f ∘ DoubleCoset.mk Γ U.toSubgroup ∈
      matching r.factor.incl ν S recip (fun g => (ρ g.val).val.trace)

theorem NormForm.attached {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (P : Points B N) (hd : B.definite) (norm : B.NormTheorem)
    [Finite (Classes P.diagonal.range U.toSubgroup)]
    (A : AbelianInput R) (hp : AwayFromTwo p) (full : N.UnitLevel U p)
    (localN : LocalNormMap N r ν) {χ : 𝔸ᶠ[F]ˣ →* K₂ˣ}
    {f : Classes P.diagonal.range U.toSubgroup → K₂} (h : NormForm N χ f) :
    Attached N R p r ν S cp recip f := by
  obtain ⟨η,lc,e⟩ := A.artin χ h.finite h.locally_constant (h.positive P rfl hd norm)
  have unram := (e p (fun _ => h.unramified full)).1
  refine ⟨characterPair η A.cyclotomic,pair_continuous _ _ lc A.continuous,
    pair_kernel _ _ unram (A.good p hp).1,?_,h.local_action localN _ _ _⟩
  intro q
  have atq := (e q.val (fun _ => h.unramified (Norms.good_units q))).2
    (N.ν (Norms.operator cp q).element) ⟨Norms.away_operator cp q,Norms.norm_operator cp q⟩
  rw [pair_trace,(A.good q.val q.property.odd).2,atq]
  exact h.eigen cp q

end
end ACSP.LocalGroups
