import ACSP.Restriction
import ACSP.Frequency

/-!
# Passing the character in Proposition 4.6 to a unitary group

We allow the two completions and the map between them to vary. The
conjugator is required to fix just the vector under consideration.
The exclusion on the smaller group concerns the full character space V.
-/
namespace ACSP
open Kernel Frequency
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {E A F B k : Type*} [Group E] [Group F] [Group A] [Group B]
    [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalGroup E] [IsTopologicalGroup F]
    [Field k] {p : E →* A} {q : F →* B} {φ : F →* E} {ψ : B →* A}

theorem Kernel.smooth_adelicV [TopologicalSpace B] [CompactSpace q.ker]
    (onto : Function.Surjective q) (op : IsOpenMap q) (v : V q.ker k) :
    IsLocallyConstant (fun b => adelicV k onto (ker_inner q) b v) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [← Set.image_preimage_eq ((fun b => adelicV k onto (ker_inner q) b v) ⁻¹' {y}) onto]
  apply op
  convert (smooth_V (E := F) v).isOpen_fiber y using 1
  ext a
  simp only [Set.mem_preimage,adelicV_apply]
  rfl

namespace Detection

theorem restrict_adelic (onto : Function.Surjective p) (onto' : Function.Surjective q)
    (cont : Continuous φ) (square : ∀ a, p (φ a) = ψ (q a))
    (b : B) (x : X E p.ker k) :
    restrictX k cont square (adelic k onto (ker_inner p) (ψ b) x) =
      adelic k onto' (ker_inner q) b (restrictX k cont square x) := by
  obtain ⟨a,rfl⟩ := onto' b
  obtain ⟨f,rfl⟩ := (invariants E p.ker k).mkQ_surjective x
  rw [← square,adelic_apply,adelic_apply,onX_apply,restrictX_apply,restrictX_apply,onX_apply]
  exact congrArg (invariants F q.ker k).mkQ (restriction_action cont square a f)

variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [CompactSpace L] [TotallyDisconnectedSpace L] [TopologicalSpace B] [CompactSpace q.ker]

/-- An eigenvector in the larger quotient detected on a conjugate subgroup
gives an actual eigenvector on the smaller congruence kernel. -/
theorem transfer (onto : Function.Surjective p) (onto' : Function.Surjective q)
    (op : IsOpenMap q) (cont : Continuous φ) (square : ∀ a, p (φ a) = ψ (q a))
    {j : L →* B} (cj : Continuous j) {i : L →* A} (b : A)
    (transported : ∀ g, ψ (j g) = b * i g * b⁻¹)
    (χ : L →* kˣ) (lc : IsLocallyConstant χ)
    (orders : ∀ N : OpenNormalSubgroup L, (Nat.card (L ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (x : X E p.ker k) (fix : adelic k onto (ker_inner p) b x = x)
    (det : restrictX k cont square x ≠ 0)
    (eig : Eigen ((adelic k onto (ker_inner p)).comp i) χ x) :
    ∃ v : V q.ker k, v ≠ 0 ∧ Eigen ((adelicV k onto' (ker_inner q)).comp j) χ v ∧
      (invariants F q.ker k).mkQ v = restrictX k cont square x := by
  let ρ := adelic k onto (ker_inner p)
  let σ := adelicV k onto' (ker_inner q)
  let π := (invariants F q.ker k).mkQ
  obtain ⟨v,hv⟩ := (invariants F q.ker k).mkQ_surjective (restrictX k cont square x)
  have inv : ρ b⁻¹ x = x := by
    calc
      _ = ρ b⁻¹ (ρ b x) := congrArg (ρ b⁻¹) fix.symm
      _ = x := by rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
  have eq (g : L) : π ((σ.comp j) g v) = (χ g : k) • π v := by
    have desc : π (σ (j g) v) = adelic k onto' (ker_inner q) (j g) (π v) := by
      obtain ⟨a,ha⟩ := onto' (j g)
      unfold σ π
      rw [← ha,adelicV_apply,adelic_apply,onX_apply]
    have e : ρ (i g) x = (χ g : k) • x := eig g
    have move : ρ (ψ (j g)) x = (χ g : k) • x := by
      rw [transported,map_mul,map_mul,LinearEquiv.mul_apply,inv,
        LinearEquiv.mul_apply,e,map_smul,show ρ b x = x from fix]
    rw [MonoidHom.comp_apply,desc,show π v = _ from hv,
      ← restrict_adelic onto onto' cont square,move,map_smul]
  have finite : FiniteOrbit (σ.comp j) χ v :=
    finite_of_smooth ((smooth_adelicV onto' op v).comp_continuous cj) lc orders
  obtain ⟨w,ew,hw⟩ := lift_eigen _ _ finite π eq
  refine ⟨w,?_,ew,hw.trans hv⟩
  intro z
  exact det ((hw.trans hv).symm.trans (by rw [z,map_zero]))

end Detection
end ACSP
