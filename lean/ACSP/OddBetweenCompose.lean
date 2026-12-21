import ACSP.OddDescentBetween
import ACSP.OddDescentAction

/-! # Precomposition by a descended endomorphism -/
namespace ACSP.Inversion.Integrality.Between
noncomputable section
variable {R W Z X Y : Type} [Ring R] [Ring W] [AddCommGroup Z]
    [AddCommGroup X] [AddCommGroup Y] {ι : R →+* W} {E : R →+* AddMonoid.End Z}
    {φ : Z →+ X} {ψ : Z →+ Y}

def pre (u : descentRing ι E φ) : between ι E φ ψ →+ between ι E φ ψ where
  toFun f := ⟨(f.val.1 * u.val,f.val.2.comp (value u)),by
    obtain ⟨m,om,a,ha,e⟩ := f.property
    obtain ⟨n,on,b,hb,d⟩ := value_spec u
    refine ⟨m*n,om.mul on,a*b,?_,fun z => ?_⟩
    · change ι (a*b) = (m*n) • (f.val.1 * u.val)
      rw [map_mul,ha,hb,smul_mul_assoc,mul_smul_comm,mul_smul]
    rw [map_mul]
    change ψ (E a (E b z)) = (m*n) • f.val.2 (value u (φ z))
    rw [e,d,map_nsmul,mul_smul]⟩
  map_zero' := Subtype.ext (Prod.ext (zero_mul u.val) (AddMonoidHom.ext fun _ => rfl))
  map_add' f g := Subtype.ext (Prod.ext (add_mul f.val.1 g.val.1 u.val)
    (AddMonoidHom.ext fun _ => rfl))

end
end ACSP.Inversion.Integrality.Between
