import ACSP.FiniteIsometryEntries
import ACSP.AdelicTypeC

/-! # Scalar extension to the finite adele ring gives the restricted product -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Hermitian.ScalarPoints.Equations
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "M" => groups B d
local notation "T" => factors B d
local notation "A" => 𝔸ᶠ[F]

open MvPolynomial
local notation "Hₐ" => herm B.a B.b d 𝔸ᶠ[F]

def component (v : HeightOneSpectrum (𝓞 F)) : 𝔸ᶠ[F] →ₐ[F] v.adicCompletion F where
  toFun x := x v
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def pointAt (v : HeightOneSpectrum (𝓞 F)) : (Hₐ).group →* (M).G v :=
  ((T).model v).symm.toMonoidHom.comp
    (ScalarPoints.push B.a B.b d _ _ (component v).toRingHom (component v).comp_algebraMap)

theorem pointAt_entries (v : HeightOneSpectrum (𝓞 F)) (x : (Hₐ).group) (l : Vars I) :
    coords B d v (pointAt B d v x) l = entries B.a B.b d x l v := by
  rw [coords_eq]
  exact entries_push B.a B.b d (component v) x l

theorem pointAt_integral (x : (Hₐ).group) : ∀ᶠ v in cofinite, pointAt B d v x ∈ (M).K v := by
  have h : ∀ᶠ v : Pl in cofinite, ∀ l, entries B.a B.b d x l v ∈ v.adicCompletionIntegers F :=
    eventually_all.mpr fun l => (entries B.a B.b d x l).property
  filter_upwards [coords_integral B d,h] with v hv e
  exact (hv _).mpr fun l => by rw [pointAt_entries]; exact e l

def family : (Hₐ).group →* (M).H where
  toFun x := RestrictedProduct.mk (fun v => pointAt B d v x) (pointAt_integral B d x)
  map_one' := by apply RestrictedProduct.ext; exact fun v => map_one (pointAt B d v)
  map_mul' x y := by apply RestrictedProduct.ext; exact fun v => map_mul (pointAt B d v) x y

theorem family_entries (x : (Hₐ).group) : finiteEntries B d (family B d x) = entries B.a B.b d x :=
  funext fun l => FiniteAdeleRing.ext F fun v => pointAt_entries B d v x l

theorem family_bijective : Function.Bijective (family B d) := by
  constructor
  · intro x y e
    apply entries_injective B.a B.b d
    rw [← family_entries,← family_entries,e]
  intro g
  let f : Poly F I →ₐ[F] 𝔸ᶠ[F] := aeval (finiteEntries B d g)
  have at_v (v : Pl) : ∀ l, ((component v).comp f) (equations B.a B.b d l) = 0 := by
    apply (solutions B.a B.b d _).mpr
    refine ⟨(T).model v (g v),fun l => ?_⟩
    rw [AlgHom.comp_apply,← coords_eq]
    unfold f
    rw [aeval_X]
    rfl
  have vanishes (l : Eqs I) : f (equations B.a B.b d l) = 0 :=
    FiniteAdeleRing.ext F fun v => at_v v l
  obtain ⟨x,hx⟩ := (solutions B.a B.b d f).mp vanishes
  refine ⟨x,(finiteEntries_closed B d).injective ?_⟩
  rw [family_entries]
  exact funext fun l => (hx l).symm.trans (aeval_X _ l)

def adelicPoints : (Hₐ).group ≃* (M).H := MulEquiv.ofBijective (family B d) (family_bijective B d)

theorem adelic_diagonal (g : (B.hermitian d).group) :
    adelicPoints B d (ScalarPoints.push B.a B.b d (RingHom.id F) (algebraMap F A)
      (algebraMap F A) rfl (ScalarPoints.rational d B g)) = diagonal B d g := by
  apply RestrictedProduct.ext
  intro v
  apply ((T).model v).injective
  change (T).model v (pointAt B d v _) = (T).model v ((T).loc v g)
  rw [IsometryFactors.loc_apply]
  exact (ScalarPoints.push_comp B.a B.b d (RingHom.id F) (algebraMap F A)
    (algebraMap F (v.adicCompletion F)) (algebraMap F A) rfl (component v).toRingHom
    (component v).comp_algebraMap (ScalarPoints.rational d B g)).trans
      (ScalarPoints.rational_local d B (algebraMap F (v.adicCompletion F)) g)

theorem adelic_topology :
    IsClosedEmbedding (fun g : (M).H => entries B.a B.b d ((adelicPoints B d).symm g)) := by
  have eq : (fun g : (M).H => entries B.a B.b d ((adelicPoints B d).symm g)) =
      finiteEntries B d := by
    funext g
    obtain ⟨x,rfl⟩ := (adelicPoints B d).surjective g
    rw [MulEquiv.symm_apply_apply]
    exact (family_entries B d x).symm
  rw [eq]
  exact finiteEntries_closed B d

end
end ACSP.Arithmetic.FiniteIsometries
