import ACSP.DepthConjugation
import ACSP.OverCompact

/-! # Restriction to the kernel of the local projection at one positive depth -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
open Kernel Levels Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {E k : Type} [Field k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {q : E →* GroupSp I P} (onto : Function.Surjective q)
    (int : Integral O) (mem : t ∈ O) (nz : t ≠ 0)
local notation "Bₜ" => subgroup I int mem nz
local notation "μ" => adelicV k onto (ker_inner q)

def restriction : V (pre q (Bₜ)) k →ₗ[k] fixedSpace O t (μ) :=
  (restrict (ker_le q (Bₜ))).codRestrict _ (by
    intro f g hg
    obtain ⟨a,rfl⟩ := onto g
    let x : pre q (Bₜ) := ⟨a,hg⟩
    rw [adelicV_apply]
    apply Subtype.ext
    funext y
    exact at_conj f x⁻¹ (Subgroup.inclusion (ker_le q (Bₜ)) y))

variable (op : IsOpenMap q) {r : ℕ} (unit : (r:k) ≠ 0)
    (lim : ∀ a : subgroup I int mem nz, Tendsto (fun n : ℕ => a^(r^n)) atTop (𝓝 1))

include op unit lim in
theorem restriction_injective : Function.Injective (restriction (k := k) onto int mem nz) := by
  intro f g eq
  apply unique_at (over_open op (Bₜ).toSubgroup) unit lim
  intro z
  exact congrFun (congrArg Subtype.val (congrArg Subtype.val eq))
    (below q (Bₜ).toSubgroup z)

include op unit lim in
theorem restriction_surjective [ProperSpace P] [TotallyDisconnectedSpace P]
    [TotallyDisconnectedSpace E] (proper : IsProperMap q) :
    Function.Surjective (restriction (k := k) onto int mem nz) := by
  have : TotallyDisconnectedSpace (Matrix (I ⊕ I) (I ⊕ I) P) :=
    inferInstanceAs (TotallyDisconnectedSpace ((I ⊕ I) → (I ⊕ I) → P))
  have : CompactSpace (Bₜ).toSubgroup := subgroup_compact int mem nz I
  intro f
  have inv (g : E) (hg : q g ∈ (Bₜ)) (x y : q.ker) (eq : y.val = g*x.val*g⁻¹) :
      f.val.val y = f.val.val x := by
    have e := f.property (q g⁻¹) (by rw [map_inv]; exact (Bₜ).inv_mem hg)
    rw [adelicV_apply] at e
    have h := congrFun (congrArg Subtype.val e) x
    rw [onV_apply,inv_inv] at h
    exact (congrArg f.val.val (show y = g • x from Subtype.ext eq)).trans h
  obtain ⟨F,e⟩ := over_invariant (K := (Bₜ).toSubgroup) proper onto op unit lim f.val inv
  refine ⟨F,Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
  exact e (Subgroup.inclusion (ker_le q (Bₜ)) x) x rfl

end
end ACSP.Sp.Parameter.Depth
