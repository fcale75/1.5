import ACSP.AdjointEuler

/-! # The invariant line when inertia acts through an abelian group -/
namespace ACSP.Adjoint
open Matrix
noncomputable section
variable {k : Type} [Field k] [CharZero k]
local notation "M" => Matrix (Fin 2) (Fin 2) k
local notation "L" => GL (Fin 2) k
variable {G : Type} [Group G] (I : Subgroup G) (τ : G →* GL (Fin 2) k)

theorem fixed_span (ab : ∀ g ∈ I, ∀ h ∈ I, Commute (τ g) (τ h))
    {g : G} (hg : g ∈ I) (nz : part (τ g).val ≠ 0) :
    ∃ x : fixed I τ, x.val = part (τ g).val ∧
      ∀ y : fixed I τ, ∃ a : k, a • x = y := by
  have mem : part (τ g).val ∈ fixed I τ :=
    ⟨trace_part _,fun h hh => part_comm (congrArg Units.val (ab g hg h hh).eq)⟩
  refine ⟨⟨_,mem⟩,rfl,fun y => ?_⟩
  obtain ⟨a,ha⟩ := line_of_commuting nz (trace_part _) y.property.1
    (part_comm (y.property.2 g hg).symm)
  exact ⟨a,Subtype.ext ha⟩

variable [normal : I.Normal] (f : G)

include normal in
theorem euler_line (nonzero : euler I τ f 1 ≠ 0)
    (ab : ∀ g ∈ I, ∀ h ∈ I, Commute (τ g) (τ h))
    {g : G} (hg : g ∈ I) (nz : part (τ g).val ≠ 0) :
    Module.finrank k (fixed I τ) = 1 ∧
    ∃ a : k, a ≠ 1 ∧ part (τ g).val * (τ f).val = a • ((τ f).val * part (τ g).val) ∧
      ∀ z : k, euler I τ f z = 1 - z*a := by
  obtain ⟨x,hx,span⟩ := fixed_span I τ ab hg nz
  have nx : x ≠ 0 := fun h => nz (hx.symm.trans (congrArg Subtype.val h))
  have dim := (finrank_eq_one_iff_of_nonzero x nx).mpr
    (eq_top_iff.mpr (fun y _ => Submodule.mem_span_singleton.mpr (span y)))
  obtain ⟨a,ha⟩ := span (geometric I τ f x)
  have scalar : geometric I τ f = a • LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨b,rfl⟩ := span y
    rw [map_smul,← ha,LinearMap.smul_apply,LinearMap.id_apply,smul_comm]
  have eu (z : k) : euler I τ f z = 1 - z*a := by
    rw [euler,scalar,smul_smul,
      show (LinearMap.id : Module.End k (fixed I τ)) - (z*a) • LinearMap.id = (1 - z*a) • LinearMap.id by
        apply LinearMap.ext
        intro y
        simp only [LinearMap.sub_apply, LinearMap.smul_apply,LinearMap.id_apply,sub_smul,one_smul],
      LinearMap.det_smul,dim,pow_one,LinearMap.det_id,mul_one]
  refine ⟨dim,a,fun e => nonzero (by rw [eu,e,mul_one,sub_self]),?_,eu⟩
  have eq : a • x.val = ((τ f)⁻¹).val * x.val * (τ f).val := congrArg Subtype.val ha
  rw [← hx,← Matrix.mul_smul,eq,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]

end
end ACSP.Adjoint
