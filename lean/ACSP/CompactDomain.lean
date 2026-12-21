import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# A compact Hausdorff integral domain is local

The intersection of aS and 1-(1-a)S is a compact multiplicative
semigroup containing a. An idempotent in it must be zero or one.
-/
namespace ACSP.LocalHamilton
open Topology
noncomputable section

theorem compact_local (S : Type) [CommRing S] [IsDomain S] [TopologicalSpace S]
    [IsTopologicalRing S] [T2Space S] [CompactSpace S] : IsLocalRing S := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  let X := Set.range (fun b : S => a*b)
  let Y := Set.range (fun b : S => 1-(1-a)*b)
  have cx : IsCompact X := isCompact_range (continuous_const.mul continuous_id)
  have cy : IsCompact Y := isCompact_range (continuous_const.sub (continuous_const.mul continuous_id))
  have mem : a ∈ X ∩ Y := ⟨⟨1,mul_one _⟩,⟨1,by ring⟩⟩
  have mul : ∀ x ∈ X ∩ Y, ∀ y ∈ X ∩ Y, x*y ∈ X ∩ Y := by
    rintro x ⟨⟨b,hb⟩,⟨c,hc⟩⟩ y ⟨_,⟨d,hd⟩⟩
    exact ⟨⟨b*y,by dsimp only at hb ⊢; rw [← mul_assoc,hb]⟩,⟨c+x*d,by rw [← hc,← hd]; ring⟩⟩
  obtain ⟨z,⟨⟨b,hb⟩,⟨c,hc⟩⟩,hz⟩ := exists_idempotent_in_compact_subsemigroup
    (fun _ => continuous_id.mul continuous_const) _ ⟨a,mem⟩ (cx.inter cy) mul
  rcases mul_eq_zero.mp (show z*(z-1) = 0 by rw [mul_sub,mul_one,hz,sub_self]) with h|h
  · right
    exact ⟨⟨1-a,c,(sub_eq_zero.mp (hc.trans h)).symm,
      (mul_comm _ _).trans (sub_eq_zero.mp (hc.trans h)).symm⟩,rfl⟩
  left
  exact ⟨⟨a,b,hb.trans (sub_eq_zero.mp h),
    (mul_comm _ _).trans (hb.trans (sub_eq_zero.mp h))⟩,rfl⟩

theorem module_local (R S : Type) [CommRing R] [IsDomain R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [CompactSpace R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [Module.Free R S] : IsLocalRing S := by
  let _ := moduleTopology R S
  have : IsModuleTopology R S := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing R S
  let e := (Module.finBasis R S).equivFun
  have c : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have ci : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have := (show S ≃ₜ (Fin (Module.finrank R S) → R) from ⟨e.toEquiv,c,ci⟩).symm
  have : T2Space S := this.t2Space
  have : CompactSpace S := e.symm.surjective.compactSpace ci
  exact compact_local S

end
end ACSP.LocalHamilton

