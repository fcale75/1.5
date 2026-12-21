import ACSP.OddDescentRing

/-! # The action of the descended ring is well defined -/
namespace ACSP.Inversion.Integrality
noncomputable section
variable {R W Y X : Type} [Ring R] [Ring W] [AddCommGroup Y] [AddCommGroup X]
    {ι : R →+* W} {E : R →+* AddMonoid.End Y} {φ : Y →+ X}
    {x z : W} {f g : AddMonoid.End X}

variable (inj : Function.Injective ι) (surj : ∀ n : ℕ, Odd n → Function.Surjective (n • φ))



include inj surj in
theorem Descends.unique (h : Descends ι E φ x f) (k : Descends ι E φ x g) : f = g := by
  obtain ⟨m,om,u,hu,e⟩ := h
  obtain ⟨n,on,v,hv,d⟩ := k
  have eq : n • u = m • v := inj (by rw [map_nsmul,map_nsmul,hu,hv,smul_comm])
  apply AddMonoidHom.ext
  intro t
  obtain ⟨y,rfl⟩ := surj (n*m) (on.mul om) t
  change f ((n*m) • φ y) = g ((n*m) • φ y)
  rw [map_nsmul,map_nsmul,mul_smul,mul_smul,smul_comm n m (g (φ y)),← e,← d]
  have a := congrArg (fun r : R => φ (E r y)) eq
  rw [map_nsmul E,map_nsmul E] at a
  change φ (n • E u y) = φ (m • E v y) at a
  rwa [map_nsmul,map_nsmul] at a

def value (u : descentRing ι E φ) : AddMonoid.End X :=
  Classical.choose (show ∃ f, Descends ι E φ u.val f from u.property)

theorem value_spec (u : descentRing ι E φ) : Descends ι E φ u.val (value u) :=
  Classical.choose_spec (show ∃ f, Descends ι E φ u.val f from u.property)

def evaluate (E : R →+* AddMonoid.End Y) (inj : Function.Injective ι)
    (surj : ∀ n : ℕ, Odd n → Function.Surjective (n • φ)) :
    descentRing ι E φ →+* AddMonoid.End X where
  toFun := value
  map_zero' := Descends.unique inj surj (value_spec _) ⟨1,odd_one,0,by simp,by simp⟩
  map_one' := Descends.unique inj surj (value_spec _) (Descends.one ι E φ)
  map_add' a b := Descends.unique inj surj (value_spec _) ((value_spec a).add (value_spec b))
  map_mul' a b := Descends.unique inj surj (value_spec _) ((value_spec a).mul (value_spec b))

include surj in
theorem descend_criterion {n : ℕ} (odd : Odd n) (u : R) (hu : ι u = n • x)
    (kill : ∀ y, n • φ y = 0 → φ (E u y) = 0) : x ∈ descentRing ι E φ := by
  let b := φ.comp (E u)
  have le : (n • φ).ker ≤ b.ker := fun y hy => kill y hy
  let h := (n • φ).liftOfSurjective (surj n odd) ⟨b,le⟩
  refine ⟨h,n,odd,u,hu,fun y => ?_⟩
  change φ (E u y) = n • h (φ y)
  rw [← map_nsmul h]
  exact ((n • φ).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv (surj n odd))
    ⟨b,le⟩ y).symm


end
end ACSP.Inversion.Integrality

