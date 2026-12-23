import ACSP.CosetAverage
import ACSP.AdmissibleDensity

/-! # Projection to the character of a compact group -/
namespace ACSP.Gelfand
open Frequency Wild
noncomputable section
variable {K : Type} [Group K] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {ρ : K →* Y ≃ₗ[ℂ] Y} {χ : K →* ℂˣ}

def eigenspace (ρ : K →* Y ≃ₗ[ℂ] Y) (χ : K →* ℂˣ) : Submodule ℂ Y where
  carrier := {x | Eigen ρ χ x}
  zero_mem' := fun g => by simp
  add_mem' := fun {x y} hx hy g => by rw [map_add,hx g,hy g,smul_add]
  smul_mem' := fun c x hx g => by rw [map_smul,hx g,smul_comm]

structure Projection (ρ : K →* Y ≃ₗ[ℂ] Y) (χ : K →* ℂˣ) where
  op : Module.End ℂ Y
  eig : ∀ x, Eigen ρ χ (op x)
  preserve : ∀ (x : Y) (W : Submodule ℂ Y), (∀ g, twist ρ χ g x - x ∈ W) → op x - x ∈ W

theorem Projection.fixed (P : Projection ρ χ) {x : Y} (hx : Eigen ρ χ x) : P.op x = x := by
  apply sub_eq_zero.mp
  exact P.preserve x ⊥ (fun g => by rw [(fixed_iff _ _ _).mpr hx g,sub_self]; exact zero_mem _)

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [TotallyDisconnectedSpace K]

omit [TotallyDisconnectedSpace K] in
theorem orders (N : OpenNormalSubgroup K) :
    (Nat.card (K ⧸ N.toOpenSubgroup.toSubgroup) : ℂ) ≠ 0 := by
  let M := N.toOpenSubgroup.toSubgroup
  have : Finite (K ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := K ⧸ M)).ne'

theorem projection_exists (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    (lc : IsLocallyConstant χ) : Nonempty (Projection ρ χ) := by
  choose p eig mod using fun x => average ρ χ (finite_of_smooth (sm x) lc orders)
  let q := (relations ρ χ).mkQ
  have eq (x : Y) : q (p x) = q x := by
    rw [← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply mod
    intro g
    have h : ρ g x - (χ g : ℂ) • x ∈ relations ρ χ := Submodule.subset_span ⟨(g,x),rfl⟩
    simpa only [twist,smul_sub,← mul_smul,Units.inv_mul,one_smul] using
      (relations ρ χ).smul_mem (χ g)⁻¹.val h
  let E := eigenspace ρ χ
  have inj (x y : Y) (hx : x ∈ E) (hy : y ∈ E) (h : q x = q y) : x = y := by
    by_contra n
    exact occurs_of_eigen ρ χ (compact_averages ρ χ orders sm lc) _
      (sub_ne_zero.mpr n) (E.sub_mem hx hy) (by rw [show (relations ρ χ).mkQ = q from rfl,map_sub,h,sub_self])
  exact ⟨⟨{
    toFun := p
    map_add' := fun x y => inj _ _ (eig _) (E.add_mem (eig x) (eig y)) (by simp only [eq,map_add])
    map_smul' := fun c x => inj _ _ (eig _) (E.smul_mem c (eig x)) (by simp only [eq,map_smul,RingHom.id_apply])
  },eig,mod⟩⟩

end
end ACSP.Gelfand
