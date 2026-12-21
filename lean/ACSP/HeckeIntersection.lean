import ACSP.ConvolutionComparison
import ACSP.AllLocalLevels
import ACSP.SimNext

/-! # The intermediate level of a Hecke correspondence

The principal levels are normal in one another. The two maps from
the intersection level to the original level have multipliers 1 and g. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {q n : ℕ} {g : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" q => fullLevel t I q
local notation "P" q => LocalLevel.principal t I q

open Matrix Depth Shear
open scoped Matrix

omit [Fintype I] in
theorem principal_deck {b : G} (hb : b ∈ (K q)) (n : ℕ) : Admits n n b := by
  let O := PadicInt.subring t
  have int : ∃ C : Option I → GL (Fin 3) O, addScalar t I b = integral O C := by
    choose X hX using (show addScalar t I b ∈ Sim.P t (Option I) (2*q+1) from hb).2
    refine ⟨fun i => (invertible t (2*q+1) (X i)).unit,Prod.ext rfl (funext fun i => ?_)⟩
    apply Units.ext
    rw [hX i]
    exact congrArg O.subtype.mapMatrix (invertible t (2*q+1) (X i)).unit_spec.symm
  obtain ⟨C,eq⟩ := int
  intro u hu
  change addScalar t I (b⁻¹*u*b) ∈ Sim.P t (Option I) (2*n+1)
  rw [map_mul,map_mul,map_inv,eq]
  exact normal_integral (invertible t (2*n+1)) C _ hu

namespace LocalLevel

def intersection (q : ℕ) (g : G) : LocalLevel t I := by
  let f := (MulAut.conj g⁻¹).toMonoidHom
  have c : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have op : IsOpen (((K q).comap f) : Set (G)) := (full_open q).preimage c
  refine ⟨OrderDual.toDual ((K q) ⊓ (K q).comap f),(full_open q).inter op,?_⟩
  exact (isCompact_iff_compactSpace.mpr (full_compact q)).inter_right
    (Subgroup.isClosed_of_isOpen _ op)

theorem mem_intersection {x : G} :
    x ∈ (intersection q g).group ↔ x ∈ (K q) ∧ g⁻¹*x*g ∈ (K q) := by
  change (x ∈ (K q) ∧ g⁻¹*x*(g⁻¹)⁻¹ ∈ (K q)) ↔ _
  rw [inv_inv]

theorem left_leg (q : ℕ) (g : G) : (P q) ≤ intersection q g :=
  show (intersection q g).group ≤ K q from fun _ h => (mem_intersection.mp h).1

theorem right_leg (q : ℕ) (g : G) : (intersection q g).allows (P q) g :=
  fun _ h => (mem_intersection.mp h).2

theorem below_intersection (e : q ≤ n) (h : Admits n q g) :
    intersection q g ≤ P n :=
  show (K n) ≤ (intersection q g).group from fun _ m =>
    mem_intersection.mpr ⟨full_anti e m,h _ m⟩

end LocalLevel
end
end ACSP.Picard.Sim.Ball
