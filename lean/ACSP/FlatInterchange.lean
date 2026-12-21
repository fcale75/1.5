import ACSP.OddSquare

/-!
# The integral obstruction for a pair exchanged by conjugation

Work in the ambient finite group. No quotient group scheme is needed.
Translation by x interchanges (0,x+y) with (x,y). The differences
for the first pair are invariant and those for the second pair
are anti-invariant. Associated nonzero differences are impossible.
-/
namespace ACSP.IntegralPoints
open TensorProduct
open Algebra.TensorProduct (productMap)
noncomputable section

variable {R S A X : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    [CommRing A] [Algebra R A] [AddCommGroup X]

theorem no_exchange (D : QuadraticRing R S) (Δ : A →ₐ[R] A ⊗[R] A)
    (P : X → A →ₐ[R] S) (inj : Function.Injective P)
    (law : ∀ x y a, productMap (P x) (P y) (Δ a) = P (x+y) a)
    {x y : X} (ne : x ≠ y) (two : x+x = 0)
    (fixed : ∀ a, D.σ (P 0 a) = P 0 a)
    (sum : ∀ a, D.σ (P (x+y) a) = P (x+y) a)
    (swap : ∀ a, D.σ (P x a) = P y a) (back : ∀ a, D.σ (P y a) = P x a) :
    False := by
  obtain ⟨a,b,nz,ass⟩ := differences Δ (P 0) (P (x+y)) (P x) (P y) (inj.ne ne)
    (fun a => by rw [law,add_zero]) (fun a => by rw [law,← add_assoc,two,zero_add])
    (fun a => by rw [law,two]) (law x y)
  apply D.not_associated nz _ _ ass
  · rw [map_sub,fixed,sum]
  · rw [map_sub,swap,back,neg_sub]

end
end ACSP.IntegralPoints
