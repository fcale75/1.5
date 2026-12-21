import ACSP.PrimeDenominator

/-! # Endomorphisms descended through a quotient and odd multiplication -/
namespace ACSP.Inversion.Integrality
noncomputable section
variable {R W Y X : Type} [Ring R] [Ring W] [AddCommGroup Y] [AddCommGroup X]
    {ι : R →+* W} {E : R →+* AddMonoid.End Y} {φ : Y →+ X}
    {x z : W} {f g : AddMonoid.End X}


/-- The rational matrix x is represented on the quotient by f when an
odd multiple of x acts upstairs, compatibly with the same multiple of f. -/
def Descends (ι : R →+* W) (E : R →+* AddMonoid.End Y) (φ : Y →+ X)
    (x : W) (f : AddMonoid.End X) : Prop :=
  ∃ n : ℕ, Odd n ∧ ∃ u : R, ι u = n • x ∧ ∀ y, φ (E u y) = n • f (φ y)

namespace Descends

theorem one (ι : R →+* W) (E : R →+* AddMonoid.End Y) (φ : Y →+ X) :
    Descends ι E φ 1 1 :=
  ⟨1,odd_one,1,by rw [map_one,one_smul],fun y => by rw [map_one,one_smul]; rfl⟩

theorem neg (h : Descends ι E φ x f) : Descends ι E φ (-x) (-f) := by
  obtain ⟨n,odd,u,hu,e⟩ := h
  exact ⟨n,odd,-u,by rw [map_neg,hu,smul_neg],fun y => by
    rw [map_neg]
    change φ (-E u y) = n • (-f (φ y))
    rw [map_neg,e,smul_neg]⟩

theorem add (h : Descends ι E φ x f) (k : Descends ι E φ z g) : Descends ι E φ (x+z) (f+g) := by
  obtain ⟨m,om,u,hu,e⟩ := h
  obtain ⟨n,on,v,hv,d⟩ := k
  refine ⟨m*n,om.mul on,n • u + m • v,?_,fun y => ?_⟩
  · rw [map_add,map_nsmul,map_nsmul,hu,hv,smul_add,mul_smul,mul_smul,smul_comm n m x]
  · rw [map_add,map_nsmul,map_nsmul]
    change φ (n • E u y + m • E v y) = (m*n) • (f (φ y) + g (φ y))
    rw [map_add,map_nsmul,map_nsmul,e,d,smul_add,mul_smul,mul_smul,smul_comm n m (f (φ y))]

theorem mul (h : Descends ι E φ x f) (k : Descends ι E φ z g) : Descends ι E φ (x*z) (f*g) := by
  obtain ⟨m,om,u,hu,e⟩ := h
  obtain ⟨n,on,v,hv,d⟩ := k
  refine ⟨m*n,om.mul on,u*v,?_,fun y => ?_⟩
  · rw [map_mul,hu,hv,smul_mul_assoc,mul_smul_comm,mul_smul]
  · rw [map_mul]
    change φ (E u (E v y)) = (m*n) • f (g (φ y))
    rw [e,d,map_nsmul,mul_smul]

end Descends

def descentRing (ι : R →+* W) (E : R →+* AddMonoid.End Y) (φ : Y →+ X) : Subring W where
  carrier := {x | ∃ f, Descends ι E φ x f}
  one_mem' := ⟨_,Descends.one ι E φ⟩
  zero_mem' := ⟨0,1,odd_one,0,by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.add k⟩
  neg_mem' := by
    rintro _ ⟨_,h⟩
    exact ⟨_,h.neg⟩
  mul_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.mul k⟩


end
end ACSP.Inversion.Integrality

