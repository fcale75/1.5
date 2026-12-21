import ACSP.QuotientProjection

/-! # The quotient on the complementary elliptic power -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T : TatePower F I k (I × J)} {w : Omega k}
    (q : TateQuotient T X)

namespace TateQuotient
variable [CharZero D] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
    (h : PowerTate T w S (Hamilton.action b ha hb d)) (i : I) (v : OddPlace F)
local notation "pr" => q.action w (q.projector ha hb b h i)

/-- Extend by zero at the distinguished factor, with basis index first in the source. -/
def insertOther {I J k : Type} [DecidableEq I] [Field k] [CharP k 2] (i : I) :
    (J × {j : I // j ≠ i} → Points k) →+ (I × J → Points k) where
  toFun x p := if h : p.1 = i then 0 else x (p.2,⟨p.1,h⟩)
  map_zero' := by funext p; split <;> rfl
  map_add' x y := by funext p; simp only [Pi.add_apply]; split <;> simp

local notation "Other" => J × {j : I // j ≠ i}
local notation "ins" => insertOther (J := J) (k := k) i

omit [Fintype I] [Fintype J] [DecidableEq J] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k] in
theorem insertOther_injective : Function.Injective ins := by
  intro x y e
  funext ⟨u,j⟩
  simpa [insertOther,j.property] using congrFun e (j.val,u)

omit [Fintype I] [Fintype J] [DecidableEq J] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k] in
theorem insertOther_sub (x : I × J → Points k) :
    ins (fun p => x (p.2.val,p.1)) = x - keep i x := by
  funext p
  by_cases e : p.1 = i <;> simp [insertOther,keep,e]

def otherMap : (Other → Points k) →+ (pr).ker :=
  (q.φ.comp ins).codRestrict _ fun x => by
    change pr (q.φ (ins x)) = 0
    rw [q.projector_quotient]
    have e : keep i (ins x) = 0 := by
      funext p
      by_cases e : p.1 = i <;> simp [insertOther,keep,e]
    rw [e,map_zero]

local notation "rest" => q.otherMap ha hb b h i

theorem otherMap_onto : Function.Surjective rest := by
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := q.onto x
  change pr (q.φ y) = 0 at hx
  rw [q.projector_quotient] at hx
  refine ⟨fun p => y (p.2.val,p.1),Subtype.ext ?_⟩
  change q.φ (ins _) = q.φ y
  rw [insertOther_sub,map_sub,hx,sub_zero]

theorem otherMap_ker : (rest).ker = T.subgroup.comap ins := by
  rw [← q.ker]
  ext x
  exact ⟨fun e => congrArg Subtype.val (show rest x = 0 from e),fun e => Subtype.ext e⟩

theorem otherMap_ker_finite : Finite (rest).ker := by
  have : Finite T.subgroup := Set.finite_coe_iff.mpr T.finite_subgroup
  rw [q.otherMap_ker]
  exact Finite.of_injective (fun x : T.subgroup.comap ins => (⟨ins x.val,x.property⟩ : T.subgroup))
    fun _ _ e => Subtype.ext (insertOther_injective i (congrArg Subtype.val e))

theorem otherMap_killed (x : Other → Points k) (hx : rest x = 0) :
    (T.index * T.index) • x = 0 := by
  have mem : x ∈ (rest).ker := hx
  rw [q.otherMap_ker] at mem
  apply insertOther_injective i
  rw [map_nsmul,map_zero]
  exact T.bounds.choose_spec.killed mem

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit
