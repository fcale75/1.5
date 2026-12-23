import ACSP.DihedralMetaplecticOrder
import ACSP.DihedralInfiniteGeometry

/-! # The geometry theorem from the actions on disjoint pairs

The arithmetic inputs are the order of the metaplectic kernel and
its vanishing after one omits a sufficiently general degree-one place.
The only remaining construction is the affine action on disjoint pairs.
-/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Hermitian.QuaternionModel Module Kernel Topology
open Filter NumberField IsDedekindDomain
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] [CharZero D] [AddCommGroup W] [Module D W]
    [FiniteDimensional D W]
    {B : QuaternionModel F D} {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F}
    (sig : Signature H σ e a) (hd : B.definite) {m : ℕ} (dim : 3 + m = finrank D W)
local notation "L" => FiniteIsometries.groups B (sig.diagonal m)
local notation "δ" => FiniteIsometries.diagonal B (sig.diagonal m)
local notation "law" => PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
local notation "ρ" => isometryDiagonal sig law dim

set_option maxHeartbeats 2500000 in
theorem geometry_from_actions (r : ℕ) [Fact r.Prime] [Fact (2 < r)]
    (k : Type) [Field k] [CharP k r] (U : OpenSubgroup (L).H)
    (cp : IsCompact (U : Set (L).H)) (mp : TheoremB.allPlacesC F)
    (away : ∀ᶠ v in Filter.cofinite, FiniteIsometries.AtOdd.degreeOne v → TrivialAway (δ) v)
    (actions : ∀ d : CircleGenerator (GroupOf (ρ) U) (p (ρ) U).ker,
      ActionsOnDisjoint H (ρ) U σ d.sign k) :
    ∃ d : CircleGenerator (GroupOf (ρ) U) (p (ρ) U).ker,
      (∀ S J, RationalSpace H σ S → RationalSpace H σ J → Separated H σ S J →
        Distinguishes r d.sign (subspaceKernel H (ρ) U S) (subspaceKernel H (ρ) U J)) ∧
      (∀ S J, RationalSpace H σ (S ⊔ J) →
        ¬ Distinguishes r d.sign (subspaceKernel H (ρ) U S) (subspaceKernel H (ρ) U J)) ∧
      Infinite (congruence (ρ) U cp).ker ∧
      ∃ q : (congruence (ρ) U cp).ker →* Target r, Continuous q ∧ Function.Surjective q ∧
        ∀ c, (q c).right = d.sign (kernelEquiv (ρ) U cp c) := by
  have := FiniteIsometries.signature_perfect B hd sig m
  have : Group.IsPerfect H.group := Group.IsPerfect.ofSurjective
    (f := (sig.coordinates law dim).toMonoidHom) (sig.coordinates law dim).surjective
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have dense := FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) law neg pos
  have dense' := change_dense (δ) (sig.coordinates law dim).symm dense.dense
  have : SecondCountableTopology (L).H := FiniteIsometries.second B (sig.diagonal m) U cp
  let d := arithmeticGenerator cp dense' (metaplectic_order sig hd dim U cp mp)
  obtain ⟨t,ht,_,_,x,hx⟩ := (unbounded_of_degree_one B away).one 2
  have summand := summand_sign sig law dim hd dense' cp d x (hx.in_coordinates (sig.coordinates law dim).symm)
  exact ⟨d,fun S J => distinguish_disjoint H S J (ρ) U σ d.sign k d.lc summand (actions d) r,
    fun S J h => no_quotient H S J (ρ) U σ d.sign r summand h,
    infinite_of_actions sig hd dim r k U cp d.lc d.invariant summand (actions d)⟩

end
end ACSP.Arithmetic.Dihedral
