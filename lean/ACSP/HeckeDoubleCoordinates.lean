import ACSP.HeckeConvolution
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Double cosets for compact open K

The cosets in KgK are the image of K in the discrete space G/K.
Thus each finitely supported function on double cosets defines a Hecke function. -/
namespace ACSP.Picard.CosetInduction
open MulOpposite
noncomputable section
variable {G k : Type} [Group G] [Field k] {K : Subgroup G}
local notation "X" => G ⧸ K
local notation "M" => (G ⧸ K) →₀ k
local notation "H" => hecke K k
local notation "δ" => Finsupp.single (QuotientGroup.mk (1:G) : G ⧸ K) (1:k)

namespace HeckeFunction

local notation "D" => DoubleCoset.Quotient (K : Set G) K

def classOf (K : Subgroup G) : G ⧸ K → DoubleCoset.Quotient (K : Set G) K :=
  Quotient.lift (DoubleCoset.mk K K) (by
    intro a b h
    exact DoubleCoset.eq.mpr ⟨1,K.one_mem,a⁻¹*b,QuotientGroup.leftRel_apply.mp h,
      by rw [one_mul,mul_inv_cancel_left]⟩)

def doubleValue (f : HeckeFunction K k) (c : D) := f.value c.out

theorem doubleValue_mk (f : HeckeFunction K k) (x : G) :
    f.doubleValue (DoubleCoset.mk K K x) = f.value x := by
  obtain ⟨a,ha,b,hb,e⟩ := DoubleCoset.mk_out_eq_mul K K x
  rw [doubleValue,e,right _ _ hb,left _ _ ha]

theorem doubleValue_class (f : HeckeFunction K k) (x : X) :
    f.doubleValue (classOf K x) = f.weights x := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  exact doubleValue_mk f y

def doubleWeights (f : HeckeFunction K k) : (D) →₀ k :=
  Finsupp.ofSupportFinite f.doubleValue (by
    apply (Set.Finite.image (classOf K) f.weights.hasFiniteSupport).subset
    intro c hc
    exact ⟨QuotientGroup.mk c.out,hc,DoubleCoset.out_eq' c⟩)

variable [TopologicalSpace G] [IsTopologicalGroup G] (opn : IsOpen (K : Set G))
    (cp : IsCompact (K : Set G))
include opn cp

theorem finite_fiber (c : D) : {x : X | classOf K x = c}.Finite := by
  let _ : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology opn
  let j : G → G ⧸ K := fun a => QuotientGroup.mk (a*c.out)
  have ct : Continuous j := QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
  apply (cp.image ct).finite_of_discrete.subset
  intro x hx
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  have eq : DoubleCoset.mk K K c.out = DoubleCoset.mk K K y :=
    (DoubleCoset.out_eq' c).trans (show DoubleCoset.mk K K y = c from hx).symm
  obtain ⟨a,ha,b,hb,hy⟩ := DoubleCoset.eq.mp eq
  exact ⟨a,ha,by rw [hy]; exact (QuotientGroup.mk_mul_of_mem _ hb).symm⟩

theorem double_bijective : Function.Bijective (doubleWeights (K := K) (k := k)) := by
  constructor
  · intro f h e
    have eq : f.weights = h.weights := by
      ext x
      rw [← doubleValue_class,← doubleValue_class h]
      exact DFunLike.congr_fun e _
    cases f
    cases h
    cases eq
    rfl
  intro v
  have fin : (Function.support (fun x : X => v (classOf K x))).Finite := by
    apply (Set.Finite.biUnion v.hasFiniteSupport (fun c _ => finite_fiber opn cp c)).subset
    intro x hx
    exact Set.mem_iUnion.mpr ⟨classOf K x,Set.mem_iUnion.mpr ⟨hx,rfl⟩⟩
  let w := Finsupp.ofSupportFinite _ fin
  have fix : ∀ a ∈ K, perm K k a w = w := by
    intro a ha
    ext i
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective i
    rw [translate_apply]
    exact congrArg v (DoubleCoset.eq.mpr ⟨a,ha,1,K.one_mem,by rw [mul_inv_cancel_left,mul_one]⟩ :
      DoubleCoset.mk K K (a⁻¹*x) = DoubleCoset.mk K K x)
  refine ⟨⟨w,fix⟩,?_⟩
  ext c
  change v (DoubleCoset.mk K K c.out) = v c
  rw [DoubleCoset.out_eq']

end HeckeFunction
end
end ACSP.Picard.CosetInduction
