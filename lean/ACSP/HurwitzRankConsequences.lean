import ACSP.HurwitzTransferEquivariance
import ACSP.HurwitzOtherRanks

/-!
# What the even relation ranks imply for cocycles

A full rank calculation gives a primitive for every cocycle.
For the exceptional twist the two evaluations at the origin
detect the one-dimensional cohomology.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module Words Presentation groupCohomology
noncomputable section
variable {k : Type} [Field k] (V : Rep.{0} k H)

def AllPrincipal : Prop :=
  ∀ c : H → V, (∀ g h, c (g*h) = V.ρ g (c h) + c g) →
    ∃ v, ∀ g, c g = V.ρ g v - v

def Detected (e : V →ₗ[k] k) : Prop :=
  ∀ c : H → V, (∀ g h, c (g*h) = V.ρ g (c h) + c g) →
    e (c B) = e (c A) → ∃ v, ∀ g, c g = V.ρ g v - v

theorem of_solution (c : H → V) (hc : ∀ g h, c (g*h) = V.ρ g (c h) + c g)
    (solve : ∀ z : (stack V).ker, (∀ i, z.val i = c (PresentedGroup.of i)) →
      z ∈ (cob V).range) : ∃ v, ∀ g, c g = V.ρ g v - v := by
  let d : cocycles₁ V := ⟨c,(mem_cocycles₁_iff _).mpr hc⟩
  have m : evaluate V d ∈ (stack V).ker := by
    rw [stack_kernel,← range_evaluate]
    exact ⟨d,rfl⟩
  obtain ⟨v,e⟩ := solve ⟨_,m⟩ (fun _ => rfl)
  have eq : principal V v = d := evaluate_injective V (congrArg Subtype.val e)
  exact ⟨v,fun g => congrFun (congrArg Subtype.val eq.symm) g⟩

theorem principal_of_rank {m : ℕ} (b : Basis (Fin m) k V)
    (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0)
    (rank : (matrix V b).rank = m) : AllPrincipal V := by
  intro c hc
  exact of_solution V c hc (fun z _ => Subspace.cob_onto b free rank z)

theorem detected_of_kernel (e : V →ₗ[k] k)
    (ker : (differenceAtZero V e).ker = (cob V).range) : Detected V e := by
  intro c hc same
  apply of_solution V c hc
  intro z hz
  rw [← ker,LinearMap.mem_ker]
  change e (z.val true) - e (z.val false) = 0
  rw [hz,hz]
  exact sub_eq_zero.mpr same

theorem vanishes (all : AllPrincipal V) : finrank k (H1 V) = 0 := by
  have sur : Function.Surjective (H1π V).hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have zero (x : H1 V) : x = 0 := by
    obtain ⟨c,rfl⟩ := sur x
    obtain ⟨v,h⟩ := all c.val ((mem_cocycles₁_iff _).mp c.property)
    apply LinearMap.mem_ker.mp
    rw [← principal_range]
    exact ⟨v,Subtype.ext (funext h).symm⟩
  have : Subsingleton (H1 V) := ⟨fun x y => (zero x).trans (zero y).symm⟩
  exact finrank_zero_of_subsingleton


end
end ACSP.Hurwitz.FiniteModel
