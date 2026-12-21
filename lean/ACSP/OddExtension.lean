import ACSP.FlatCoordinates

/-!
# The integral quadratic extension defined by the interchange character

Assume the usual descriptions of the two rings of integers by
integrality and Galois invariance. A square root of the given
radicand is integral, and every element outside the kernel acts
on the quadratic ring by the same involution.
-/
namespace ACSP.TwoLines
open IntegralPoints IsDiscreteValuationRing
noncomputable section

variable {G W R S Ω : Type} [Group G] [Group W]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Field Ω] [Algebra R Ω]
    {ε : Quadratic G} {j : W →* G} {τ : W →* (Ω ≃ₐ[R] Ω)}

structure QuadraticData (S : Type) [CommRing S] [Algebra R S]
    (τ : W →* (Ω ≃ₐ[R] Ω)) (ε : Quadratic G) (j : W →* G) where
  ι : S →ₐ[R] Ω
  inj : Function.Injective ι
  base : Function.Injective (algebraMap R Ω)
  rational : ∀ z, IsIntegral R z → (∀ g, τ g z = z) → ∃ r, algebraMap R Ω r = z
  integral : ∀ z, (∃ s, ι s = z) ↔ IsIntegral R z ∧ ∀ g, ε (j g) = 1 → τ g z = z
  a : R
  odd : Odd (addVal R a).toNat
  t : Ω
  root : t^2 = algebraMap R Ω a
  character : ∀ g, ε (j g) = 1 ↔ τ g t = t

namespace QuadraticData
variable (D : QuadraticData S τ ε j)

theorem same {g h : W} (eq : ε (j g) = ε (j h)) (s : S) : τ g (D.ι s) = τ h (D.ι s) := by
  have mem := ((D.integral _).mp ⟨s,rfl⟩).2 (h⁻¹*g)
    (by rw [map_mul,map_inv,map_mul,map_inv,eq,inv_mul_cancel])
  rw [← mul_inv_cancel_left h g,map_mul,AlgEquiv.mul_apply,mem]

theorem restricted {w : W} (hw : ε (j w) ≠ 1) :
    ∃ σ : S ≃ₐ[R] S, ∀ s, D.ι (σ s) = τ w (D.ι s) := by
  let f := (τ w).toAlgHom.comp D.ι
  have img (s : S) : ∃ z, D.ι z = f s := by
    apply (D.integral _).mpr
    have h := (D.integral _).mp ⟨s,rfl⟩
    refine ⟨IsIntegral.map (τ w) h.1,?_⟩
    intro g hg
    change τ g (τ w (D.ι s)) = τ w (D.ι s)
    rw [← AlgEquiv.mul_apply,← map_mul]
    exact D.same (by rw [map_mul,map_mul,hg,one_mul]) _
  obtain ⟨σ,hσ⟩ := factor_point D.inj f img
  have sq : σ.comp σ = AlgHom.id R S := by
    apply AlgHom.ext
    intro s
    apply D.inj
    rw [AlgHom.comp_apply,hσ]
    change τ w (D.ι (σ s)) = D.ι s
    rw [hσ]
    change τ w (τ w (D.ι s)) = D.ι s
    rw [← AlgEquiv.mul_apply,← map_mul]
    exact ((D.integral _).mp ⟨s,rfl⟩).2 _ (by rw [map_mul,map_mul]; exact quadratic_mul hw hw)
  exact ⟨AlgEquiv.ofAlgHom σ σ sq sq,hσ⟩

include D in
theorem extension {w : W} (hw : ε (j w) ≠ 1) : Nonempty (OddExtension S τ ε j) := by
  obtain ⟨σ,hσ⟩ := D.restricted hw
  have fixed (s : S) (h : σ s = s) : ∃ r, algebraMap R S r = s := by
    have eq (g : W) : τ g (D.ι s) = D.ι s := by
      by_cases hg : ε (j g) = 1
      · exact ((D.integral _).mp ⟨s,rfl⟩).2 _ hg
      rw [D.same (quadratic_eq hg hw),← hσ,h]
    obtain ⟨r,hr⟩ := D.rational _ ((D.integral _).mp ⟨s,rfl⟩).1 eq
    exact ⟨r,D.inj (by rw [D.ι.commutes,hr])⟩
  have int : IsIntegral R D.t :=
    IsIntegral.of_pow (n := 2) (by decide) (by rw [D.root]; exact isIntegral_algebraMap)
  obtain ⟨t,ht⟩ := (D.integral D.t).mpr ⟨int,fun g => (D.character g).mp⟩
  have eq : (τ w D.t)^2 = D.t^2 := by rw [← map_pow,D.root,AlgEquiv.commutes]
  have neg := eq_or_eq_neg_of_sq_eq_sq _ _ eq |>.resolve_left
    (fun h => hw ((D.character w).mpr h))
  have base : Function.Injective (algebraMap R S) := by
    intro a b h
    apply D.base
    rw [← D.ι.commutes,← D.ι.commutes,h]
  have root : t^2 = algebraMap R S D.a := D.inj (by rw [map_pow,ht,D.root,D.ι.commutes])
  have anti : σ t = -t := D.inj (by rw [hσ,map_neg,ht,neg])
  refine ⟨⟨⟨σ,base,fixed,D.a,D.odd,t,root,anti⟩,D.ι,D.inj,
    fun z a b => (D.integral z).mpr ⟨a,b⟩,?_⟩⟩
  intro g hg s
  exact (hσ s).trans (D.same (quadratic_eq hw hg) s)

end QuadraticData
end
end ACSP.TwoLines
