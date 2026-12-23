import ACSP.HurwitzBothRanks
import ACSP.DepthTwoOrbits

/-! # A nontrivial action of the finite quotient is detected by an element of order p -/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine FiniteModel Sp Matrix
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]
    {p : ℕ} [Fact p.Prime] (C : CentralQuotient (ZMod p) G)

local notation "M₃" => Matrix (Fin 3) (Fin 3) (ZMod p)

theorem upper_period (B : M₃) (b : B.IsSymm) : upper B b ^ p = 1 := by
  have e (n : ℕ) : upper B b ^ n = upper ((n : ZMod p) • B) (b.smul _) := by
    induction n with
    | zero =>
      apply Subtype.ext
      rw [pow_zero]
      change (1 : Matrix _ _ _) = fromBlocks 1 ((↑(0 : ℕ) : ZMod p) • B) 0 1
      simp [fromBlocks_one]
    | succ n ih =>
      rw [pow_succ,ih,← upper_add]
      apply Subtype.ext
      change fromBlocks 1 ((n : ZMod p) • B + B) 0 1 =
        fromBlocks 1 ((↑(n+1) : ZMod p) • B) 0 1
      rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  rw [e]
  have z := e 0
  rw [pow_zero] at z
  simpa using z.symm

variable {V : Type} [AddCommGroup V] [Module k V] (ρ : G →* V ≃ₗ[k] V)

include C in
theorem moving_element (nt : ¬ ∀ (g : G) (x : V), ρ g x = x) :
    ∃ (g : G) (x : V), g^p = 1 ∧ ρ g x ≠ x := by
  by_contra! h
  have full : (ρ.comp C.π).ker = ⊤ := by
    apply top_unique
    rw [← normal_generation]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨B,b,rfl⟩
    refine MonoidHom.mem_ker.mpr (LinearEquiv.ext fun x => h _ x ?_)
    rw [← map_pow,upper_period,map_one]
  apply nt
  intro g x
  obtain ⟨a,rfl⟩ := C.onto g
  have e : ρ (C.π a) = 1 := MonoidHom.mem_ker.mp
    (show a ∈ (ρ.comp C.π).ker by rw [full]; trivial)
  rw [e]
  rfl

end
end ACSP.Hurwitz.LevelSpace
