import ACSP.HamiltonInfinitude
import ACSP.LocalWeilEvaluation
import ACSP.HamiltonFromIsogenies

/-!
# The Hamilton tower at the place of the two translates

Choose a section vanishing at the negative point and nonzero at the
positive point. The sum of its translates lies in the image of 1 + J.
Detection in this image suffices at the chosen place.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

variable {J' : Type} [Preorder J'] [IsDirectedOrder J']
    {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : PolarizationDuality k R} {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'} {P : UniversalTheta Ω C C'}

variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace F} {D₁ : Sections (k := k) v X Y U}
    {E' : Evaluation k M W} {t : M →ₗ[k] M}

variable [CharP k 2] [IsAlgClosed k]


set_option maxHeartbeats 3200000 in
theorem hamilton_local_product [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (dense : DenseRange ρ) {H : Operators A S i}
    (init : H.Initial) (G : ExternalProduct H D₁ Q E' t) :
    S.occurrence i v k dense := by
  let D := S.product i
  have : NeBot (𝓝[≠] (0 : I → FieldAt v)) := OddProduct.punctured i
  have ring := OddProduct.ring (S.tower i v) (S.theta i v) (S.integral i v)
  have cond := H.conductor v
  have lc := ring.constant cond
  have nt := ring.nontrivial cond
  have half' := half v.val v.property
  obtain ⟨φ,ball⟩ := ring.exists_ball k I
  let d₀ : Datum (ringAt v) lc φ := ⟨nt,cond,half',ball⟩
  let ω := d₀.weil i
  have cov : Covariant lc ω := d₀.covariance i
  let M₀ := cov.model nt i ball.one ball.reflect
  have eval (f : Test k I (FieldAt v)) : M₀.val f = f.val := rfl
  obtain ⟨z,e,_⟩ := Q.witness
  obtain ⟨y,hy,hp⟩ := Set.not_subset.mp D₁.opposite
  have hn : D₁.eval (-v.fraction) y = 0 := hy
  have nz : D₁.eval v.fraction y + D₁.eval (-v.fraction) y ≠ 0 := by rw [hn,add_zero]; exact hp
  obtain ⟨f,common,int⟩ := (cond.intertwiner lc half' ball nt (H.law v)
    (show Theta.Fixed (Sp.Parameter.lattice (ringAt v)) (H.u v) (G.base z y)
      from G.integral z y v)).exists
  let fac := (H.lifts init.trivial v).factor dense i cov
    (cyclic lc nt (fun h => zero_ne_one (h ▸ ball.one)))
    (cond.fixed lc half' ball)
    (fun g hg => cov.spherical nt cond half' ball _ (S.integral i v g hg))
    (cov.smooth nt i cond half' ball) int
    (by rw [common]; exact fun w _ => G.integral z y w)
    (by rw [common]; exact G.invariant e _)
  obtain ⟨s,proj,sq⟩ := D.root (S.reflect i)
  let μ := op lc (ReflectionRoot.shift i v.fraction) φ
  have value : E.Value (A.middle H.pointAt).toLinearMap (f (M₀.difference μ))
      (D₁.eval v.fraction y + D₁.eval (-v.fraction) y) := by
    unfold μ
    rw [ball.pair M₀ eval int i v.fraction,common]
    exact G.value z e y
  have fix : ω (fac.π s.val) (M₀.difference μ) = M₀.difference μ := by
    change ω (D.π v s.val) _ = _
    rw [proj]
    exact ReflectionRoot.fixes_pair i M₀ cov φ
      (cov.spherical nt cond half' ball _ (ReflectionRoot.integral i (ringAt v))) v.fraction
  exact from_local_evaluation (S.tower i v).levels (S.compact_level i) dense
    (D.continuous_w v (S.place v).pr) (D.onto_w v) fac (D.fixed_outside v) M₀
    (eval φ) ball.one (ball.even M₀ eval) μ H.pointAt nz value s fix (D.two_le v sq)
    cov nt v.decay (v.nonzero k)

set_option maxHeartbeats 1800000 in
theorem hamilton_local_tate [Group.FG (Arithmetic.lattice ρ (S.level i))]
    {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F I k Z X₀}
    (dense : DenseRange ρ)
    (T₀ : TateData T₁ A S i) (ranks : T₁.Ranks)
    (J₀ : Operators.Geometry A S (T₁.level 1).space P J)
    (G : ExternalProduct (T₀.action dense J₀.basis).isogenies.operators D₁ Q E' t (T₁.level 1).space) :
    S.occurrence i v k dense := by
  suffices ∀ (H : Operators A S i) (first : Submodule k Z), H.initial = first →
      Operators.Geometry A S first P J → ExternalProduct H D₁ Q E' t first →
      S.occurrence i v k dense from
    this _ _ ((T₀.action dense J₀.basis).initial_eq ranks) J₀ G
  intro H first eq geo prod
  subst first
  exact hamilton_local_product dense (Operators.InitialGeometry.initial geo) prod

variable {R₀ : Type} [Group R₀]

structure HamiltonAt (S : Choices B d) (i : I) (v : OddPlace F) (δ : R₀ →* (L).H)
    (k : Type) [Field k] [CharP k 2] : Prop extends HamiltonResult S i δ k where
  atPlace : ∃ dense : DenseRange δ, ∃ _ : Group.FG (lattice δ (S.level i)),
    S.containsWeil i v δ k dense

set_option maxHeartbeats 460000 in
omit [IsAlgClosed k] in
theorem HamiltonAt.all_places (S : Choices B d) (i : I) (σ : R₀ →* (L).H)
    (h : ∀ w : OddPlace F, HamiltonAt S i w σ k) (v : OddPlace F) :
    Conclusion (R := R₀) S i σ k := by
  obtain ⟨dense,fg,_⟩ := (h v).atPlace
  refine ⟨dense,⟨fg,fun w => ?_⟩,(h v).infinite⟩
  obtain ⟨_,_,hit⟩ := (h w).atPlace
  exact hit

set_option maxHeartbeats 2000000 in
omit [IsAlgClosed k] in
theorem at_place_in_coordinates (α : R₀ ≃* (B.hermitian d).group)
    [Group.FG (lattice ρ (S.level i))] (dense : DenseRange ρ)
    (occ : S.occurrence i v k dense)
    (h : HamiltonResult S i ((ρ).comp α.toMonoidHom) k) :
    HamiltonAt S i v ((ρ).comp α.toMonoidHom) k := by
  let σ := (ρ).comp α.toMonoidHom
  have dσ : DenseRange σ := change_dense ρ α dense
  have fg : Group.FG (lattice σ (S.level i)) := change_lattice_fg α
  refine ⟨h,dσ,fg,?_⟩
  apply S.contains_of_occurs i v σ dσ
  exact Occurs.coordinates α occ

end HamiltonSplit
end
end ACSP.Arithmetic
