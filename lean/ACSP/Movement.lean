import ACSP.OddDivision
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Moving the class before restriction in Proposition 4.1

At one split place use a noncentral component of the reflection.
At a second place a torus element contracts subgroups which together
generate the local group.
-/
namespace ACSP.Detection
open scoped commutatorElement
open Topology

variable {G k X : Type*} [Group G] [Field k] [AddCommGroup X] [Module k X]

theorem noncentral_commutator [Group.IsPerfect G] {s : G} (hs : s ∉ Subgroup.center G) :
    ∃ g, ⁅s,g⁆ ∉ Subgroup.center G := by
  by_contra! h
  let d : G →* Subgroup.center G := {
    toFun g := ⟨⁅s,g⁆,h g⟩
    map_one' := Subtype.ext (Commute.one_right s).commutator_eq
    map_mul' := by
      intro a b
      apply Subtype.ext
      change ⁅s,a*b⁆ = ⁅s,a⁆ * ⁅s,b⁆
      calc
        _ = ⁅s,a⁆ * (a * ⁅s,b⁆ * a⁻¹) := by simp only [commutatorElement_def]; group
        _ = _ := by rw [Subgroup.mem_center_iff.mp (h b) a,mul_assoc _ a a⁻¹,
          mul_inv_cancel,mul_one] }
  apply hs
  apply Subgroup.mem_center_iff.mpr
  intro g
  have eq : d g = 1 := Abelianization.commutator_subset_ker d Group.IsPerfect.mem_commutator
  exact (commutatorElement_eq_one_iff_mul_comm.mp
    (show ⁅s,g⁆ = 1 from congrArg Subtype.val eq)).symm

theorem moved [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    (ρ : G →* X ≃ₗ[k] X) (S : X ≃ₗ[k] X)
    (s : G) (hs : s ∉ Subgroup.center G)
    (conj : ∀ g, S * ρ g = ρ (s*g*s⁻¹) * S)
    (noFixed : ∀ x, (∀ g, ρ g x = x) → x = 0)
    (x : X) (nz : x ≠ 0) : ∃ g, S (ρ g x) ≠ ρ g x := by
  by_contra! fix
  obtain ⟨g,ng⟩ := noncentral_commutator hs
  have acts (h : G) : ρ (s*g*s⁻¹) (ρ h x) = ρ g (ρ h x) := by
    calc
      _ = (ρ (s*g*s⁻¹)*S) (ρ h x) := by rw [LinearEquiv.mul_apply,fix]
      _ = _ := by rw [← conj,LinearEquiv.mul_apply,
          ← LinearEquiv.mul_apply (ρ g) (ρ h),← map_mul,fix]
  have kills (h : G) : ρ ⁅s,g⁆ (ρ h x) = ρ h x := by
    rw [commutatorElement_def,map_mul,LinearEquiv.mul_apply,
      ← LinearEquiv.mul_apply (ρ g⁻¹),← map_mul,acts,
      ← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left]
  let _ : MulAction G X := MulAction.compHom X ρ
  let H := MulAction.stabilizer G x
  have inCore : ⁅s,g⁆ ∈ H.normalCore := by
    intro h
    change ρ (h * ⁅s,g⁆ * h⁻¹) x = x
    rw [mul_assoc,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,kills,
      ← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  have all := OddDivision.trivial_of_noncentral (QuotientGroup.mk' H.normalCore) _ ng
    ((QuotientGroup.eq_one_iff _).mpr inCore)
  exact nz (noFixed x fun h => H.normalCore_le ((QuotientGroup.eq_one_iff h).mp (all h)))

variable [TopologicalSpace G]

def contracted (t : G) : Set G :=
  {g | ∀ U ∈ 𝓝 (1 : G), ∃ n : ℤ, t^n * g * (t^n)⁻¹ ∈ U}

theorem torus_fixed (ρ : G →* X ≃ₗ[k] X) (t : G)
    (generate : Subgroup.closure (contracted t) = ⊤)
    (smooth : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (noFixed : ∀ x, (∀ g, ρ g x = x) → x = 0) (x : X) (hx : ρ t x = x) : x = 0 := by
  let _ : MulAction G X := MulAction.compHom X ρ
  let H := MulAction.stabilizer G x
  have op : IsOpen (H : Set G) := (smooth x).isOpen_fiber x
  have le : Subgroup.closure (contracted t) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro g hg
    obtain ⟨n,hn⟩ := hg _ (op.mem_nhds H.one_mem)
    have pow := H.zpow_mem (show t ∈ H from hx) n
    have mem := H.mul_mem (H.inv_mem pow) (H.mul_mem hn pow)
    simpa [mul_assoc] using mem
  rw [generate] at le
  exact noFixed x (fun g => le (Subgroup.mem_top g))

end ACSP.Detection
