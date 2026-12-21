import ACSP.OddDescentIntegral

/-! # Descent between two quotients of a common power -/
namespace ACSP.Inversion.Integrality
noncomputable section
variable {R W Z X Y : Type} [Ring R] [Ring W] [AddCommGroup Z]
    [AddCommGroup X] [AddCommGroup Y] (ι : R →+* W) (E : R →+* AddMonoid.End Z)
    (φ : Z →+ X) (ψ : Z →+ Y)

/-- A matrix and a group homomorphism, related by an odd multiple upstairs. -/
def between : AddSubgroup (W × (X →+ Y)) where
  carrier := {t | ∃ n : ℕ, Odd n ∧ ∃ u : R, ι u = n • t.1 ∧
    ∀ z, ψ (E u z) = n • t.2 (φ z)}
  zero_mem' := ⟨1,odd_one,0,by simp,by simp⟩
  neg_mem' := by
    rintro ⟨x,f⟩ ⟨n,o,u,h,e⟩
    change ι u = n • x at h
    change ∀ z, ψ (E u z) = n • f (φ z) at e
    refine ⟨n,o,-u,?_,fun z => ?_⟩
    · change ι (-u) = n • -x
      rw [map_neg,h,smul_neg]
    rw [map_neg]
    change ψ (-E u z) = n • -f (φ z)
    rw [map_neg,e,smul_neg]
  add_mem' := by
    rintro ⟨x,f⟩ ⟨y,g⟩ ⟨m,om,u,hu,e⟩ ⟨n,on,v,hv,d⟩
    refine ⟨m*n,om.mul on,n • u + m • v,?_,fun z => ?_⟩
    · simp only [Prod.fst_add,map_add,map_nsmul,hu,hv,smul_add,mul_smul]
      rw [smul_comm n m x]
    rw [map_add,map_nsmul,map_nsmul]
    change ψ (n • E u z + m • E v z) = (m*n) • (f (φ z) + g (φ z))
    rw [map_add,map_nsmul,map_nsmul,e,d,smul_add,mul_smul,mul_smul]
    rw [smul_comm n m (f (φ z))]

namespace Between

def matrix : between ι E φ ψ →+ W :=
  (AddMonoidHom.fst _ _).comp (between ι E φ ψ).subtype

def point : between ι E φ ψ →+ (X →+ Y) :=
  (AddMonoidHom.snd _ _).comp (between ι E φ ψ).subtype

variable {ι E φ ψ}

theorem spec (f : between ι E φ ψ) :
    ∃ n : ℕ, Odd n ∧ ∃ u : R, ι u = n • matrix ι E φ ψ f ∧
      ∀ z, ψ (E u z) = n • point ι E φ ψ f (φ z) := f.property

theorem faithful (inj : Function.Injective ι) (surj : ∀ n : ℕ, Odd n → Function.Surjective (n • φ)) :
    Function.Injective (matrix ι E φ ψ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨n,o,u,h,e⟩ := spec f
  rw [hf,smul_zero] at h
  have hu := inj (h.trans (map_zero ι).symm)
  refine Subtype.ext (Prod.ext hf (show point ι E φ ψ f = 0 from AddMonoidHom.ext fun x => ?_))
  obtain ⟨z,rfl⟩ := surj n o x
  rw [AddMonoidHom.nsmul_apply,map_nsmul,← e,hu,map_zero]
  exact map_zero ψ

end Between

end
end ACSP.Inversion.Integrality
