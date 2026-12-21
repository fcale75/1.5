import ACSP.PerpendicularCut

/-! # The stabilizer of a vertex in the span of a triangle -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

local notation "V" => Vec I K
local notation "E" => axis i K
local notation "F" => dualAxis i K

local notation "L" => liftV i c
local notation "B" => Submodule K (Vec I K)

local notation "N" => mixed i c

variable (tor : ∀ a b, T i c a * T i c b = T i c (a*b))

include tor
theorem plane_radical {v w r : V} {U : B} (nz : form w v ≠ 0)
    (hv : v ∈ U) (hw : w ∈ U) (hr : r ∈ U) (ru : ∀ b ∈ pairSpace v w, form r b = 0)
    {g : M} (hg : g ∈ directions i c (Submodule.span K {r} ⊔ pairSpace v w))
    (fix : act (proj g) v = v) : g ∈ directions i c (cut U v) := by
  have av : v ∈ cut U v := ⟨hv,alt _⟩
  have ar : r ∈ cut U v := ⟨hr,by rw [skew,ru _ (pair_left _ _),neg_zero]⟩
  by_cases nr : r = 0
  · rw [nr,Submodule.span_zero_singleton,bot_sup_eq] at hg
    obtain ⟨a,rfl⟩ := pair_fixed i c tor nz hg fix
    exact dir_mem i c av a
  obtain ⟨d,nd,du⟩ := perpendicular_partner nz ru nr
  obtain ⟨t,b,l,hb,hl,rfl⟩ := radical_form i c nd ru du line_cover hg
  obtain ⟨lf,bv⟩ := radical_fixed i c nd ru du (pair_left _ _) hb t hl fix
  obtain ⟨a,rfl⟩ := pair_fixed i c tor nz hl lf
  have ab : b ∈ cut U v := ⟨pair_le hv hw hb,by rw [skew,bv,neg_zero]⟩
  exact (directions i c _).mul_mem ((directions i c _).mul_mem
    (dir_mem i c ar _) (mixed_mem i c ar ab)) (dir_mem i c av _)

theorem triangle_stabilizer {v w z : V} {U : B} (nz : form w v ≠ 0)
    (hv : v ∈ U) (hw : w ∈ U) (hz : z ∈ U)
    {g : M} (hg : g ∈ directions i c (Submodule.span K {z} ⊔ pairSpace v w))
    (fix : act (proj g) v = v) : g ∈ directions i c (cut U v) := by
  obtain ⟨r,h,ru⟩ := perpendicular_part nz z
  have hr : r ∈ U := by
    have e := U.sub_mem hz (pair_le hv hw h)
    rwa [sub_sub_cancel] at e
  apply plane_radical i c tor nz hv hw hr ru _ fix
  apply dir_mono i c _ hg
  refine sup_le (Submodule.span_le.mpr ?_) le_sup_right
  intro x hx
  have e : x = z := hx
  subst x
  exact Submodule.mem_sup.mpr ⟨r,Submodule.mem_span_singleton_self _,z-r,h,add_sub_cancel _ _⟩

end RankOne

end
end ACSP.Sp

