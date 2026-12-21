import ACSP.ThetaSquareZero

/-! # Odd multiplication on the group of translations preserving a line bundle -/
namespace ACSP.Inversion
open Module TensorProduct Algebra.TensorProduct
noncomputable section
variable {k R S D : Type} [Field k] [CharP k 2] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [CommRing D] [Algebra k D]
variable [Algebra R S] [IsScalarTower k R S]
local notation "u" => IsScalarTower.toAlgHom k R S


/-- The map from the kernel for Mⁿ to that for M is multiplication by n.
The algebra map goes in the opposite direction. -/
def PowerLaw (k R S : Type) [Field k] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] (n : ℕ) : Prop :=
  ∃ Δ : S →ₐ[k] (S ⊗[k] S), ∀ (D : Type) [CommRing D] [Algebra k D],
    ∃ (Y : Type) (_ : AddCommGroup Y) (p : (S →ₐ[k] D) ↪ Y) (q : (R →ₐ[k] D) → Y),
      (∀ f g, p ((productMap f g).comp Δ) = p f + p g) ∧
      ∀ f, q (f.comp (IsScalarTower.toAlgHom k R S)) = n • p f

theorem PowerLaw.unramified {n : ℕ} (h : PowerLaw k R S n) (odd : Odd n) :
    Algebra.FormallyUnramified R S := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I sq f g eq
  let : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨Δ,h⟩ := h
  obtain ⟨Y,addY,p,q,add,law⟩ := h B
  let a := f.restrictScalars k
  let b := g.restrictScalars k
  have near (x) : a x - b x ∈ I := Ideal.Quotient.eq.mp (DFunLike.congr_fun eq x)
  have dbl := double_equal p Δ add a b sq near
  have base : a.comp u = b.comp u := by
    apply AlgHom.ext
    exact fun r => (f.commutes r).trans (g.commutes r).symm
  have mul := (law a).symm.trans ((congrArg q base).trans (law b))
  obtain ⟨m,hm⟩ := odd
  rw [hm,mul_comm 2 m,add_smul,add_smul,mul_smul,mul_smul,dbl,one_smul,one_smul] at mul
  have lift : a = b := p.injective (add_left_cancel mul)
  exact AlgHom.ext fun x => DFunLike.congr_fun lift x

end
end ACSP.Inversion
