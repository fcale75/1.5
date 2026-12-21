import ACSP.OrbitCongruence
import ACSP.Movement
import ACSP.NormalSubgroups

/-! # Normal generation in a restricted product by a single diagonal element -/
namespace ACSP.Arithmetic
open Topology Kernel Detection
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {G A : Type} [Group G] [Group A]

theorem factor_commutator (v : Factor G A) (a : A) (g : G) :
    v.incl ⁅v.proj a,g⁆ = ⁅a,v.incl g⁆ := by
  have h := v.apart g ((v.incl (v.proj a))⁻¹ * a)
    (by rw [map_mul,map_inv,v.left,inv_mul_cancel])
  rw [map_commutatorElement,commutatorElement_def,commutatorElement_def]
  have e := congrArg (fun x => v.incl (v.proj a)*x) h.eq
  simp only [← mul_assoc,mul_inv_cancel,one_mul] at e
  have eq : v.incl (v.proj a) * v.incl g * (v.incl (v.proj a))⁻¹ =
      a * v.incl g * a⁻¹ := (eq_mul_inv_iff_mul_eq).mpr e
  rw [eq]

theorem factor_of_normal (v : Factor G A) [Group.IsPerfect G]
    (simple : CentralOrFull G) (M : Subgroup A) [M.Normal] {t : A}
    (mem : t ∈ M) (nc : v.proj t ∉ Subgroup.center G) : v.incl.range ≤ M := by
  obtain ⟨g,ng⟩ := noncentral_commutator nc
  have c : ⁅v.proj t,g⁆ ∈ M.comap v.incl := by
    rw [Subgroup.mem_comap,factor_commutator,commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc (v.incl g)]
    exact M.mul_mem mem (Subgroup.Normal.conj_mem inferInstance _ (M.inv_mem mem) _)
  have top := (simple (M.comap v.incl) inferInstance).resolve_left (fun sub => ng (sub c))
  rintro _ ⟨x,rfl⟩
  exact (show x ∈ M.comap v.incl by rw [top]; trivial)

variable {ι : Type} {L : LocalGroups ι}

theorem adelic_normal_generation
    (perf : ∀ w, Group.IsPerfect (L.G w)) (simple : ∀ w, CentralOrFull (L.G w))
    (M : Subgroup L.H) [M.Normal] (cl : IsClosed (M : Set L.H)) {t : L.H}
    (mem : t ∈ M) (nc : ∀ w, (L.factor w).proj t ∉ Subgroup.center (L.G w)) : M = ⊤ := by
  have sub (w : ι) : (L.factor w).incl.range ≤ adelic (MonoidHom.id L.H) M := by
    have := perf w
    rw [adelic,Subgroup.map_id]
    exact (factor_of_normal (L.factor w) (simple w) M mem (nc w)).trans
      M.le_topologicalClosure
  have all := factors_dense sub
  rw [adelic,Subgroup.map_id] at all
  exact top_unique (fun x _ => M.topologicalClosure_minimal le_rfl cl (all x))

end
end ACSP.Arithmetic
