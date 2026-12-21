import ACSP.CurveInvariantClass

/-! # Pulling back an invariant class by the composite of the two isogenies -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
open ProjectivePair.Cech.PicardSystem ProjectivePair.Cech.LocalFrameMap
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    {Z E : Over (Spec (CommRingCat.of k))} [GrpObj Z] [GrpObj E]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (P : PicardSystem Z.left A)
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
set_option maxHeartbeats 1500000

attribute [local instance] PicardProducts.c PicardProducts.a
open OddCohomology
variable (back : J → (Z ⟶ E)) (T : PicardProducts E)
    (coord : ∀ j (x : X), v (.ofAdd x) ≫ back j = u (.ofAdd (q.isogeny.toPower x j)))

variable [DecidableEq J] (S : PicardProducts Z) (axis : J → (E ⟶ Z))
    (inc : ∀ i (x : Points k), u (.ofAdd x) ≫ axis i = v (.ofAdd (q.φ (Pi.single i x))))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

include coord S inc in
theorem invariant_return (a : A)
    (fix : ∀ x : pt ⟶ Z, P.pullClass P (rightTranslate x).left a = a) :
    ∃ y : J → Points k, P.pullClass P ((𝟙 Z)^q.isogeny.degree).left a =
      curveSum P O back T y := by
  have res (i : J) : ∃ x, P.pullClass R (axis i).left a = O.delta x := by
    have hi : IsMonHom (axis i) := SquareZero.hom_of_labels u v (axis i)
      (AddMonoidHom.mk' (fun x => q.φ (Pi.single i x)) (by
        intro x y
        rw [Pi.single_add,map_add])) (inc i)
    exact invariant_restrict P O T a _ fix
  choose y hy using res
  let b (i : J) := R.pullClass P (back i).left (O.delta (y i))
  let d (x : X) (i : J) : J → Points k := Pi.single i (q.isogeny.toPower x i)
  have part (s : Finset J) : ∃ r : Z ⟶ Z,
      (∀ x : X, v (.ofAdd x) ≫ r = v (.ofAdd (q.φ (∑ i ∈ s, d x i)))) ∧
      P.pullClass P r.left a = ∑ i ∈ s, b i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,fun x => ?_,?_⟩
      · rw [MonObj.comp_one,Finset.sum_empty,map_zero,ofAdd_zero,map_one]
      rw [P.at_one,Finset.sum_empty]
    | @insert i s h ih =>
      obtain ⟨r,hr,e⟩ := ih
      refine ⟨(back i ≫ axis i)*r,fun x => ?_,?_⟩
      · rw [comp_mul,← Category.assoc,coord,inc,hr,Finset.sum_insert h,map_add,ofAdd_add,map_mul]
      rw [S.universal.additive P S.double P a fix,e,Finset.sum_insert h,
        Over.comp_left,P.pull_comp R P,hy]
  obtain ⟨r,hr,e⟩ := part Finset.univ
  have eq : r = (𝟙 Z)^q.isogeny.degree := by
    apply proper_ext
    intro t
    obtain ⟨x,rfl⟩ := v.surjective t
    have sum : ∑ i, d x.toAdd i = q.isogeny.toPower x.toAdd := by
      funext i
      unfold d
      rw [Finset.sum_apply,Finset.sum_eq_single i,Pi.single_eq_same]
      · exact fun j _ ne => Pi.single_eq_of_ne ne.symm _
      simp
    refine (hr x.toAdd).trans ?_
    have comp : q.φ (q.isogeny.toPower x.toAdd) = q.isogeny.degree • x.toAdd := q.isogeny.composite _
    rw [sum,comp,ofAdd_nsmul,map_pow,comp_pow,Category.comp_id]
    rfl
  exact ⟨y,eq ▸ e⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
