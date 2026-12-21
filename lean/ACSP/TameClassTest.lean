import ACSP.CentralGaloisTwist
import ACSP.CentralHeckeTwist
import ACSP.AdelicPoints
import ACSP.ProjectiveForms

/-! # Reduction of the projective test to ordinary tame compatibility -/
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
open QuadraticForms ClassSet.CentralTwist FiniteIdeles.CentralTwist
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range
local notation "normMap" => P.scalar.comp N.ν

theorem Points.norm_central (x a : L.H) : Commute ((normMap) x) a :=
  (Subgroup.mem_center_iff.mp (P.central ⟨N.ν x,rfl⟩) a).symm

theorem Points.norm_rational (x : L.H) (hx : x ∈ G) : (normMap) x ∈ G := by
  obtain ⟨a,rfl⟩ := hx
  refine ⟨scalarUnits F A (B.normUnits a),?_⟩
  rw [MonoidHom.comp_apply,P.rational_norm]
  exact (P.scalars.rational _).symm

theorem Place.trivial_norm {d : Dˣ} (h : r.localNorm N d = 1) :
    N.ν (r.factor.incl d) = 1 := by
  apply (coordinates F).injective
  rw [map_one]
  apply RestrictedProduct.ext
  intro v
  change component v (N.ν (r.factor.incl d)) = 1
  by_cases eq : v = r.v
  · subst v
    rw [N.at_place]
    change N.n r.v ((L.factor r.v).proj ((L.factor r.v).incl (r.chart d))) = 1
    rw [(L.factor r.v).left]
    exact h
  exact Units.ext (N.support r.v (r.chart d) v eq)

/-- Matching traces at almost all places with unramified Galois action. -/
def MatchesAway (N : Norms (F := F) L) (Γ : Subgroup L.H) (r : Pl)
    {U : OpenSubgroup L.H} (cu : IsCompact (U : Set L.H))
    (f : Classes Γ U.toSubgroup → K₂) (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∀ᶠ q in cofinite, (R).inertia q ≤ ρ.ker ∧ ∀ h : N.Good U r r q,
    hecke K₂ Γ U.toSubgroup (Norms.operator cu (⟨q,h⟩ : N.primes U r r)).S f =
      (ρ ((R).frob q)).val.trace • f

/-- The ordinary local comparison is needed only for representations trivial
on wild inertia. The conclusion is insensitive to summands through the norm. -/
def TameClassTest (N : Norms (F := F) L) (Γ : Subgroup L.H) (r : L.Place Dˣ) : Prop :=
  ∀ (U : OpenSubgroup L.H) (cu : IsCompact (U : Set L.H))
    (f : Classes Γ U.toSubgroup → K₂) (ρ : Galois F →* GL (Fin 2) K₂),
    (∀ i j, Continuous (fun g => (ρ g).val i j)) → (R).wild r.v ≤ ρ.ker →
    MatchesAway N Γ r.v cu f ρ →
    ∀ d ∈ principalUnits D, r.localNorm N d = 1 → ∀ x,
      f (DoubleCoset.mk Γ U.toSubgroup (x*r.factor.incl d)) =
        f (DoubleCoset.mk Γ U.toSubgroup x)

variable (cv : IsCompact (V : Set L.H))

def MatchesCenter (p r : Pl) {V : OpenSubgroup L.H} (cv : IsCompact (V : Set L.H))
    (f : Classes (G) V.toSubgroup → K₂) (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∀ᶠ q in cofinite, (R).inertia q ≤ ρ.ker ∧ ∀ h : N.Good V p r q,
    translate K₂ (G) V.toSubgroup ((normMap) (Norms.operator cv (⟨q,h⟩ : N.primes V p r)).element) f =
      (centralChar ρ ((R).frob q)).val • f

theorem MatchesCenter.twisted (ord : N.StandardAlmostEverywhere)
    {f : Classes (G) V.toSubgroup → K₂} {ρ : Galois F →* GL (Fin 2) K₂}
    {a : N.primes V p r.v → K₂}
    (center : MatchesCenter P p r.v cv f ρ)
    (eig : ∀ q, hecke K₂ (G) V.toSubgroup (Norms.operator cv q).S f = a q • f)
    (tr : ∀ q, a q = (ρ ((R).frob q.val)).val.trace) (n : ℕ) (y : L.H) :
    let ct := P.scalar_continuous.comp N.continuous
    MatchesAway N (G) r.v (CentralTwist.compact (c := normMap) ct cv)
      (change (c := normMap) ct P.norm_central n y f) (twist ρ n) := by
  let ct : Continuous (normMap) := P.scalar_continuous.comp N.continuous
  filter_upwards [center,Norms.good_cofinite ord cv p r.v] with q h good
  change N.Good V p r.v q at good
  refine ⟨twist_unramified ρ n good.odd h.1,fun hu => ?_⟩
  let hu' : N.Good (level ct V) p r.v q :=
    ⟨hu.split,hu.odd,good.first,hu.second,hu.full⟩
  rw [twist_trace]
  have e := Norms.twist_eigen cv good ct P.norm_central P.norm_rational hu' n y
    (eig ⟨q,good⟩) (h.2 good)
  rw [tr] at e
  exact e

theorem TameClassTest.scalar_fixed (ord : N.StandardAlmostEverywhere)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    (test : TameClassTest N (G) r) (div : DivisionLevel r.factor V.toSubgroup)
    {f : Classes (G) V.toSubgroup → K₂} {ρ : Galois F →* GL (Fin 2) K₂}
    {a : N.primes V p r.v → K₂}
    (center : MatchesCenter P p r.v cv f ρ)
    (eig : ∀ q, hecke K₂ (G) V.toSubgroup (Norms.operator cv q).S f = a q • f)
    (tr : ∀ q, a q = (ρ ((R).frob q.val)).val.trace)
    (cont : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (sc : WildReciprocity.Scalar (R) r.v ρ) (d : Dˣ) (hd : d ∈ principalUnits D)
    (one : r.localNorm N d = 1) : localAction (G) K₂ div.normalizes d f = f := by
  obtain ⟨n,_,tame⟩ := tame_twist ρ prime odd over cont sc
  let ct : Continuous (normMap) := P.scalar_continuous.comp N.continuous
  have h : (normMap) (r.factor.incl d) = 1 := by
    rw [MonoidHom.comp_apply,Place.trivial_norm one,map_one]
  change translate K₂ (G) V.toSubgroup (r.factor.incl d) f = f
  funext b
  rw [← out_eq' b,translate_apply (div.normalizes d)]
  apply recover ct P.norm_central P.norm_rational n h f _ b.out
  intro y
  exact test _ _ _ _ (twist_continuous ρ cont n) tame
    (center.twisted P cv ord eig tr n y) d hd one

end
end ACSP.LocalGroups
