import ACSP.HurwitzOddKernel

/-! # The compact open defined by the cubic determinant at 2 -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
open Words Levels Sp Sp.Parameter.Depth
local notation "v₂" => primeAt 2

structure CubicLevel (cover : HoroballCover) where
  χ : (atPlace (primeAt 2)).toSubgroup →* C₃
  ct : Continuous χ
  agree : ∀ g, χ (localMap (primeAt 2) g) = cubic (liftWords cover g)

theorem cubic_level (cover : HoroballCover) (dense : DenseRange (δ₀)) :
    Nonempty (CubicLevel cover) := by
  obtain ⟨χ,ct,h⟩ := cubic_local cover dense
  exact ⟨⟨χ,ct,h⟩⟩

namespace CubicLevel
variable {cover : HoroballCover} (A : CubicLevel cover)

def det := A.χ.comp (box.localFactor (v₂)).proj

def level : OpenSubgroup (L₀).H where
  toSubgroup := A.det.ker.map box.level.toSubgroup.subtype
  isOpen' := box.level.isOpen.isOpenMap_subtype_val _ ((isOpen_discrete ({1} : Set C₃)).preimage
    (A.ct.comp (box.local_pr (v₂))))

theorem le_box : A.level.toSubgroup ≤ box.level.toSubgroup := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

theorem compact : IsCompact (A.level : Set (L₀).H) :=
  box.level_compact.of_isClosed_subset A.level.isClosed A.le_box

theorem level_iff {g : (L₀).H} (h : g ∈ box.level) :
    g ∈ A.level ↔ A.det ⟨g,h⟩ = 1 := by
  constructor
  · rintro ⟨x,hx,e⟩
    have eq : x = (⟨g,h⟩ : box.level.toSubgroup) := Subtype.ext e
    rw [← eq]
    exact hx
  intro eq
  exact ⟨⟨g,h⟩,eq,rfl⟩

theorem rational (a : Linear) :
    (δ₀) (toPlane a) ∈ A.level ↔ cubic (liftWords cover a) = 1 := by
  exact (A.level_iff (integralMap a).property).trans (by
    change A.χ (localMap (v₂) a) = 1 ↔ _
    rw [A.agree])

end CubicLevel

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
