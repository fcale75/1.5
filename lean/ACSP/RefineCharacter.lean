import ACSP.CyclicQuotient
import ACSP.DiagonalCharacter

/-!
# Refining a principal-level eigenvector

The operators from P need only commute on the given vector. They
then commute on its entire cyclic span. A simultaneous character
on that span preserves every scalar relation on the original vector.
-/
namespace ACSP.Picard
open Frequency Weil Generation

variable {P : Type} {V k : Type*} [Group P] [Field k] [AddCommGroup V] [Module k V]
    (ρ : P →* V ≃ₗ[k] V)

theorem commute_cyclic (x : V) (comm : ∀ a b : P, ρ (a*b) x = ρ (b*a) x)
    (a b : P) (y : cyclic ρ x) : ρ (a*b) y.val = ρ (b*a) y.val := by
  let f := (ρ (a*b)).toLinearMap - (ρ (b*a)).toLinearMap
  have le : cyclic ρ x ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ρ (a*b) (ρ c x) - ρ (b*a) (ρ c x) = 0
    rw [sub_eq_zero,← LinearEquiv.mul_apply,← map_mul,comm _ c,map_mul,
      LinearEquiv.mul_apply,comm a b,← LinearEquiv.mul_apply,← map_mul,
      comm c,map_mul,LinearEquiv.mul_apply]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (le y.property))

variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P]
    (orders : ∀ N : OpenNormalSubgroup P,
      (Nat.card (P ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)

include orders in
theorem periods_compact (sm : ∀ x, IsLocallyConstant (fun a => ρ a x)) :
    LocalPeriods ρ := by
  intro a x
  obtain ⟨Q,_,_,p,_,unit,orb⟩ := finite_of_smooth (χ := (1 : P →* kˣ)) (sm x)
    (by rw [IsLocallyConstant.iff_eventually_eq]; intro a; exact Filter.Eventually.of_forall fun _ => rfl) orders
  have e := orb (a ^ Fintype.card Q) 1 (by rw [map_pow,pow_card_eq_one,map_one])
  exact ⟨_,unit,by simpa [twist] using e⟩

include orders in
theorem refine_character [IsAlgClosed k] (sm : ∀ x, IsLocallyConstant (fun a => ρ a x))
    (x : V) (nx : x ≠ 0) (comm : ∀ a b : P, ρ (a*b) x = ρ (b*a) x) :
    ∃ θ : P →* kˣ, IsLocallyConstant θ ∧ (∃ y, y ≠ 0 ∧ Eigen ρ θ y) ∧
      ∀ a c, ρ a x = (c : kˣ).val • x → θ a = c := by
  let M := cyclic ρ x
  let μ := Shear.restrict ρ M (orbit_stable ρ x)
  let z := generator ρ x
  have nz : z ≠ 0 := fun e => nx (congrArg Subtype.val e)
  have ab (a b : P) : Commute (μ a) (μ b) := by
    change μ a * μ b = μ b * μ a
    rw [← map_mul,← map_mul]
    exact LinearEquiv.ext (fun y => Subtype.ext (commute_cyclic ρ x comm a b y))
  have lc (y : M) : IsLocallyConstant (fun a => μ a y) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sm y.val) a] with b eq
    exact Subtype.ext eq
  obtain ⟨θ,occ⟩ := detect μ ab (periods_compact μ orders lc) z nz
  have cont := smooth_of_occurs μ occ (lc z)
  obtain ⟨y,ne,eig,_⟩ := project μ θ (MonoidHom.id _) occ (finite_of_smooth (lc z) cont orders)
  refine ⟨θ,cont,⟨y.val,fun e => ne (Subtype.ext e),fun a => congrArg Subtype.val (eig a)⟩,?_⟩
  exact fun a _ e => same occ (a := a) (Subtype.ext e)

end ACSP.Picard
