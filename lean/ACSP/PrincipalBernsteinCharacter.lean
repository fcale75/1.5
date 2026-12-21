import ACSP.BernsteinByLevels
import ACSP.PrincipalHeckeValue

/-! # The Bernstein character of the regular principal series

The scalar at every sufficiently deep level is a ring homomorphism.
It does not depend on the choice of a vector or on the way regularity
was proved. It also gives the action on every embedded representation.
-/
namespace ACSP.Picard.Sim.Ball
open Principal
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k : Type} [Fintype I] [Field k]
    {χ : Torus ℚ_[t] I →* kˣ} (tk : (t:k) ≠ 0) (m : ℕ)
    (reg : DistinctOnUnits χ (direction (t := t) ℚ_[t] m))
    [Nontrivial (space (upper ℚ_[t] I) diag χ)]
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I
local notation "C" => PrincipalHecke.center (allLevels t I k)
local notation "Z" => bernstein t I k
local notation "V" => space (upper ℚ_[t] I) diag χ
local notation "A" => series (upper ℚ_[t] I) diag χ
local notation "sm" => Principal.smooth (upper ℚ_[t] I) diag χ

include tk reg in
theorem exists_bernstein_character :
    ∃ θ : (Z) →+* k, ∀ z v, (C).act (A) (sm) z v = θ z • v := by
  obtain ⟨f,one⟩ := normalized_test (χ := χ)
  have nf : f ≠ 0 := fun eq => one_ne_zero (α := k)
    (one.symm.trans (congrFun (congrArg Subtype.val eq) 1))
  let a := fun z => ((C).act (A) (sm) z f).val 1
  have ha (z) (v) : (C).act (A) (sm) z v = a z • v := central_value tk m reg (C) f one z v
  have inj := smul_left_injective k nf
  refine ⟨{ toFun := a
            map_zero' := inj (by dsimp only; rw [← ha,map_zero,zero_smul]; rfl)
            map_one' := inj (by dsimp only; rw [← ha,map_one,one_smul]; rfl)
            map_add' := ?_
            map_mul' := ?_ },ha⟩
  · intro u v
    apply inj
    dsimp only
    rw [← ha,map_mul,Module.End.mul_apply,ha,ha,mul_smul]
  intro u v
  apply inj
  dsimp only
  rw [← ha,map_add,LinearMap.add_apply,ha,ha,add_smul]

def principalCharacter (tk : (t:k) ≠ 0) (m : ℕ)
    (reg : DistinctOnUnits χ (direction (t := t) F m)) : (Z) →+* k :=
  (exists_bernstein_character tk m reg).choose

include tk reg in
theorem principal_scalar (z : Z) (v : V) :
    (C).act (A) (sm) z v = principalCharacter tk m reg z • v :=
  (exists_bernstein_character tk m reg).choose_spec z v

include tk reg in
theorem principal_formula :
    ∃ n, ∀ q ≥ n, ∀ z, principalCharacter tk m reg z = Pivot.hecke_value χ q (C) z := by
  obtain ⟨n,h⟩ := Pivot.eventually_scalar χ (C) tk m reg
  obtain ⟨v,nv⟩ := exists_ne (0 : V)
  exact ⟨n,fun q le z => smul_left_injective k nv
    ((principal_scalar tk m reg z v).symm.trans (h q le z v))⟩

include tk reg in
theorem independent_character (n : ℕ)
    (reg' : DistinctOnUnits χ (direction (t := t) F n)) :
    principalCharacter tk m reg = principalCharacter tk n reg' := by
  obtain ⟨v,nv⟩ := exists_ne (0 : V)
  exact RingHom.ext fun z => smul_left_injective k nv
    ((principal_scalar tk m reg z v).symm.trans (principal_scalar tk n reg' z v))

include tk reg in
theorem principal_embedded {X : Type} [AddCommGroup X] [Module k X]
    {ρ : G →* X ≃ₗ[k] X} (s : Smooth ρ) (e : Embeds (upper F I) diag χ ρ)
    (z : Z) (v : X) : (C).act ρ s z v = principalCharacter tk m reg z • v := by
  obtain ⟨i,hi,eq⟩ := e
  apply hi
  rw [(C).natural ρ (A) s (sm) i eq,principal_scalar tk m reg,map_smul]

end
end ACSP.Picard.Sim.Ball
