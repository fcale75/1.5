import ACSP.OddBetweenCompose

/-! # The point formula for any integral multiple of a descended matrix -/
namespace ACSP.Inversion.Integrality.Between
noncomputable section
variable {R W Z X Y : Type} [Ring R] [Ring W] [AddCommGroup Z]
    [AddCommGroup X] [AddCommGroup Y] {ι : R →+* W} {E : R →+* AddMonoid.End Z}
    {φ : Z →+ X} {ψ : Z →+ Y}

theorem upstairs (inj : Function.Injective ι)
    (div : ∀ m : ℕ, Odd m → ∀ z : Z, ∃ t : Z, m • t = z)
    (f : between ι E φ ψ) {a : R} {n : ℕ} (h : ι a = n • matrix ι E φ ψ f) (z : Z) :
    ψ (E a z) = n • point ι E φ ψ f (φ z) := by
  obtain ⟨m,o,b,hb,e⟩ := spec f
  have eq : m • a = n • b := inj (by rw [map_nsmul,map_nsmul,h,hb,smul_comm])
  obtain ⟨t,rfl⟩ := div m o z
  have test := congrArg (fun u : R => E u t) eq
  rw [map_nsmul E,map_nsmul E] at test
  change m • E a t = n • E b t at test
  rw [map_nsmul,test,map_nsmul,e,map_nsmul,map_nsmul]

end
end ACSP.Inversion.Integrality.Between
