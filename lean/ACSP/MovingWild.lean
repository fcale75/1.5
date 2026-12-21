import ACSP.LargeGalois

/-! # Recovering projective wild ramification by a global twist

The untwisted comparison is needed only on forms moved by a principal
unit of norm one. When the original wild image is scalar, twisting the
class function by the central character preserves this motion. One
constituent of the twist still moves. Its wild image would have to be
both nontrivial and trivial, by comparison of traces away from the level.
-/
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


def MovingWild (r : L.Place Dˣ) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (f : Classes (G) V.toSubgroup → K₂),
    f ∈ cuspSpace (r := r) N (G) cv a → f ≠ 0 → CentralEigen P f →
    (¬ ∀ d ∈ principalUnits D, r.localNorm N d = 1 → localAction (G) K₂ div.normalizes d f = f) →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧
      (∀ q : N.primes V r.v r.v, (R).inertia q.val ≤ ρ.ker) ∧
      MatchesCenter P r.v r.v cv f ρ ∧ ¬ (R).wild r.v ≤ ρ.ker


variable (cv : IsCompact (V : Set L.H)) (ord : N.StandardAlmostEverywhere)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)

include ord prime odd over in
theorem MovingWild.fixed [Fintype (Classes P.diagonal.range V.toSubgroup)]
    (test : MovingWild P r) (div : DivisionLevel r.factor V.toSubgroup)
    {f : Classes (G) V.toSubgroup → K₂} {ρ : Galois F →* GL (Fin 2) K₂}
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) (tame : (R).wild r.v ≤ ρ.ker)
    (matchF : MatchesAway N (G) r.v cv f ρ)
    (d : Dˣ) (hd : d ∈ principalUnits D) (one : r.localNorm N d = 1) :
    localAction (G) K₂ div.normalizes d f = f := by
  obtain ⟨I,b,a,eig,kind⟩ := cuspidal_basis P cv r
  let T := (localAction (G) K₂ div.normalizes d).toLinearMap
  suffices f ∈ LinearMap.ker (T - LinearMap.id) from
    sub_eq_zero.mp (LinearMap.mem_ker.mp this)
  apply EigenSupport.mem b
  intro i hi
  apply LinearMap.mem_ker.mpr
  apply sub_eq_zero.mpr
  rcases kind i with norm|⟨hf,cent⟩
  · obtain ⟨χ,hχ⟩ := norm
    change translate K₂ (G) V.toSubgroup (r.factor.incl d) (b i) = b i
    funext u
    rw [← out_eq' u,translate_apply (div.normalizes d),hχ,hχ,map_mul,Place.trivial_norm one,mul_one]
  by_contra move
  obtain ⟨σ,cs,tr,_,_,wild⟩ := test V cv div (a i) (b i) hf (b.ne_zero i) cent
    (fun fix => move (fix d hd one))
  apply wild
  refine tame_of_traces prime odd over ct cs ?_ tame
  filter_upwards [matchF,Norms.good_cofinite ord cv r.v r.v] with q hm good
  rw [← tr ⟨q,good⟩]
  exact (EigenSupport.coefficient b _ (fun j => a j ⟨q,good⟩)
    (fun j => eig j ⟨q,good⟩) (hm.2 good) hi).symm


include ord prime odd over in
theorem MovingWild.all [IsUltrametricDist D] (hd : B.definite) (norm : B.NormTheorem)
    (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range))
    (test : MovingWild P r) : TameClassTest N (G) r := by
  intro U cu f ρ ct tame matchF d pd one x
  obtain ⟨V,h,cp,div⟩ := r.refine_division cu
  have := P.finite_at_level compact hd norm V r.v
  let _ := Fintype.ofFinite (Classes (G) V.toSubgroup)
  have e := test.fixed P cp ord prime odd over div ct tame (matchF.pull cp ord cu h) d pd one
  let g := f ∘ forgetLevel (G) V.toSubgroup U.toSubgroup
  change translate K₂ (G) V.toSubgroup (r.factor.incl d) g = g at e
  have atx := congrFun e (DoubleCoset.mk (G) V.toSubgroup x)
  rw [translate_apply (div.normalizes d)] at atx
  simpa only [g,Function.comp_apply,forgetLevel_mk h.le] using atx


include ord prime odd over in
theorem MovingWild.projective [IsUltrametricDist D] (hd : B.definite) (law : B.NormTheorem)
    (compact : CompactSpace (N.ν.ker ⧸ P.normOne.range))
    (h : MovingWild P r) : TraceProjectiveGalois P r := by
  intro V cv div fin a f cusp nf cent moved
  obtain ⟨ρ,ct,tr,ur,center,_⟩ := h V cv div a f cusp nf cent moved
  refine ⟨ρ,ct,tr,ur,fun sc => moved ?_⟩
  exact (h.all P ord prime odd over hd law compact).scalar_fixed P cv ord prime odd over
    div center cusp.2 tr ct sc

end
end ACSP.LocalGroups
