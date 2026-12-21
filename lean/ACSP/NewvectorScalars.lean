import ACSP.SplitNewvectorGalois

/-! # Newvectors and linear functionals under a change of coefficients -/
namespace ACSP.ClassSet
open Matrix
noncomputable section
variable {F k K Y Z : Type} [NormedField F] [Field k] [Field K]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module K Z]
    {e : k ≃+* K} (u : Y →ₛₗ[e.toRingHom] Z) (bij : Function.Bijective u)

include bij in
theorem changeFunctional (b : Y →ₗ[k] k) (nz : b ≠ 0) :
    ∃ b' : Z →ₗ[K] K, b' ≠ 0 ∧ ∀ y, b' (u y) = e (b y) := by
  let t := Equiv.ofBijective u bij
  let f (z : Z) := e (b (t.symm z))
  have val (y : Y) : f (u y) = e (b y) := by
    change e (b (t.symm (t y))) = _
    rw [t.symm_apply_apply]
  let d : Z →ₗ[K] K := {
    toFun := f
    map_add' := by
      intro z w
      obtain ⟨y,rfl⟩ := bij.2 z
      obtain ⟨x,rfl⟩ := bij.2 w
      rw [← map_add,val,val,val,map_add,map_add]
    map_smul' := by
      intro a z
      obtain ⟨y,rfl⟩ := bij.2 z
      obtain ⟨r,rfl⟩ := e.surjective a
      change f (e.toRingHom r • u y) = e r * f (u y)
      rw [← map_smulₛₗ,val,val,map_smul,smul_eq_mul,map_mul] }
  refine ⟨d,fun eq => nz ?_,val⟩
  ext y
  apply e.injective
  rw [← val,LinearMap.zero_apply,map_zero]
  exact DFunLike.congr_fun eq _

include bij in
theorem newvectorConductor.change {τ : GL (Fin 2) F →* Y ≃ₗ[k] Y}
    {δ : GL (Fin 2) F →* Z ≃ₗ[K] Z}
    (act : ∀ g y, u (τ g y) = δ g (u y)) (a : ℕ) :
    newvectorConductor τ a ↔ newvectorConductor δ a := by
  have level (p : ℝ) (n : ℕ) :
      (∃ y : Y, y ≠ 0 ∧ ∀ g, newLevel p n g → τ g y = y) ↔
      (∃ z : Z, z ≠ 0 ∧ ∀ g, newLevel p n g → δ g z = z) := by
    constructor
    · rintro ⟨y,ny,h⟩
      exact ⟨u y,fun eq => ny (bij.1 (eq.trans (map_zero u).symm)),fun g hg => by rw [← act,h g hg]⟩
    rintro ⟨z,nz,h⟩
    obtain ⟨y,rfl⟩ := bij.2 z
    exact ⟨y,fun eq => nz (by rw [eq,map_zero]),fun g hg => bij.1 (by rw [act,h g hg])⟩
  simp only [newvectorConductor,level]

end
end ACSP.ClassSet
