import ACSP.QuotientProjection

/-! # The quotient on the selected positive factor -/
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

/-- Insert the coordinates of the selected elliptic power, extending by zero. -/
def insertSelected {I J k : Type} [DecidableEq I] [Field k] [CharP k 2] (i : I) :
    (J → Points k) →+ (I × J → Points k) where
  toFun x p := if p.1 = i then x p.2 else 0
  map_zero' := by funext p; simp
  map_add' x y := by funext p; by_cases h : p.1 = i <;> simp [h]

local notation "ins" => insertSelected (J := J) (k := k) i

omit [Fintype I] [Fintype J] [DecidableEq J] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k] in
theorem insertSelected_injective : Function.Injective ins := by
  intro x y e
  funext j
  simpa [insertSelected] using congrFun e (i,j)

omit [Fintype I] [Fintype J] [DecidableEq J] [Algebra (ZMod 2) k]
    [Algebra.IsAlgebraic (ZMod 2) k] in
theorem insertSelected_keep (x : I × J → Points k) :
    ins (fun j => x (i,j)) = keep i x := by
  funext ⟨u,j⟩
  by_cases e : u = i <;> simp [insertSelected,keep,e]

def selectedMap : (J → Points k) →+ (pr).range :=
  (q.φ.comp ins).codRestrict _ fun x => by
    refine ⟨q.φ (ins x),?_⟩
    change pr (q.φ (ins x)) = q.φ (ins x)
    rw [q.projector_quotient]
    have e : keep i (ins x) = ins x := by
      funext p
      by_cases e : p.1 = i <;> simp [insertSelected,keep,e]
    rw [e]

local notation "sel" => q.selectedMap ha hb b h i

theorem selectedMap_onto : Function.Surjective sel := by
  rintro ⟨x,y,rfl⟩
  obtain ⟨z,rfl⟩ := q.onto y
  refine ⟨fun j => z (i,j),Subtype.ext ?_⟩
  change q.φ (ins _) = pr (q.φ z)
  rw [insertSelected_keep,q.projector_quotient]

theorem selectedMap_ker : (sel).ker = T.subgroup.comap ins := by
  rw [← q.ker]
  ext x
  exact ⟨fun e => congrArg Subtype.val (show sel x = 0 from e),fun e => Subtype.ext e⟩

theorem selectedMap_ker_finite : Finite (sel).ker := by
  have : Finite T.subgroup := Set.finite_coe_iff.mpr T.finite_subgroup
  rw [q.selectedMap_ker]
  exact Finite.of_injective (fun x : T.subgroup.comap ins => (⟨ins x.val,x.property⟩ : T.subgroup))
    fun _ _ e => Subtype.ext (insertSelected_injective i (congrArg Subtype.val e))

theorem selectedMap_killed (x : J → Points k) (hx : sel x = 0) :
    (T.index * T.index) • x = 0 := by
  have mem : x ∈ (sel).ker := hx
  rw [q.selectedMap_ker] at mem
  apply insertSelected_injective i
  rw [map_nsmul,map_zero]
  exact T.bounds.choose_spec.killed mem

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit
