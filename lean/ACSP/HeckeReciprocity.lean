import ACSP.IdeleReciprocity
import ACSP.HeckeAtGood

/-!
# Inertia at the split prime and Frobenius at each good prime

The supported unit witnessing ramification at the split prime
comes from the chosen integral matrix. At a good prime every local
unit comes from the full integral factor by the determinant, so the
Hecke sign is the value of the associated character on Frobenius.
-/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix Sp.Line ClassSet OddDivision FiniteIdeles Hecke
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F K D T : Type} [Field F] [NumberField F] [Field K] [TopologicalSpace K]
    [Group T] [NormedDivisionRing D]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {χ : 𝔸ᶠ[F]ˣ →* C2} (C : Associated R χ)
    {e : T →* L.H} {i : SL K →* T} {U : OpenSubgroup L.H}
    {p : Split N K} {r : LocalGroups.Place L Dˣ}

theorem Norms.realize_unit {v : HeightOneSpectrum (𝓞 F)} (h : Standard L v (N.n v))
    (z : 𝔸ᶠ[F]ˣ) (sup : Supported v z) (unit : z ∈ (FiniteIdeles.integral F).units) :
    ∃ g ∈ L.K v, N.ν ((L.factor v).incl g) = z := by
  obtain ⟨g,hg,eq⟩ := h.units (component v z) ⟨unit.1 v,unit.2 v⟩
  refine ⟨g,hg,?_⟩
  apply (coordinates F).injective
  apply RestrictedProduct.ext
  intro w
  change component w (N.ν ((L.factor v).incl g)) = component w z
  by_cases hw : w = v
  · subst w
    rw [N.at_place]
    change N.n v ((L.factor v).proj ((L.factor v).incl g)) = _
    rw [(L.factor v).left,eq]
  exact Units.ext ((N.support v g w hw).trans (sup w hw).symm)

theorem Split.sign_at_good
    (triv : ∀ x ∈ U, p.factor.proj x = 1 → normSign N.ν χ x = false)
    (cp : IsCompact (U : Set L.H)) (q : N.primes U p.v r.v) :
    normSign N.ν χ (Norms.operator cp q).element = bit (C.η (R.frob q.val)) := by
  apply C.at_prime ⟨Norms.away_operator cp q,Norms.norm_operator cp q⟩
  intro z hz hu
  obtain ⟨g,hg,rfl⟩ := Norms.realize_unit q.property.split.some z hz hu
  exact p.unramified r triv q g hg

variable [IsTopologicalRing K] [T2Space K]
    {O : Subring K} [CompactSpace O] {a : Kˣ} {w : Detection.Factor Dˣ L.H}

theorem split_inertia (b : SplitCoordinates N.ν e i a w) (op : IsOpen (O : Set K))
    (E : b.Character O) (C : Associated R E.χ) :
    ∃ g ∈ R.inertia b.norm.p, bit (C.η g) = true := by
  obtain ⟨g,hg,ram⟩ := E.ram
  exact C.ramified _ (b.norm.support g) (hg.norm_unit op N.continuous b.inc) ram

end
end ACSP.LocalGroups
