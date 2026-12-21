import ACSP.IsogenyCount
import ACSP.ThetaPowerMap

/-! # Degree of the polarization kernel at odd powers from its geometric points -/
namespace ACSP.Inversion
open Module TensorProduct Algebra.TensorProduct
noncomputable section
variable {k R S D : Type} [Field k] [CharP k 2] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [CommRing D] [Algebra k D]


variable {X : Type} [AddCommGroup X]

/-- The coordinate algebra S of the kernel for Mⁿ is finite over k.
The value d is the dimension of the single nonzero cohomology group.
The last identity is Riemann–Roch. -/
def KernelDegree (ι : (R →ₐ[k] k) ↪ X) (n d : ℕ) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra k S) (_ : FiniteDimensional k S)
    (_ : Algebra R S) (_ : IsScalarTower k R S) (p : (S →ₐ[k] k) ↪ X),
    PowerLaw k R S n ∧
    (∀ f, ι (f.comp (IsScalarTower.toAlgHom k R S)) = n • p f) ∧
    d^2 = finrank k S

variable [IsAlgClosed k] [FiniteDimensional k R] [Nontrivial R] {ι : (R →ₐ[k] k) ↪ X}

theorem KernelDegree.bound {n d : ℕ} (h : KernelDegree ι n d) (odd : Odd n)
    (zero : ∀ f, ι f = 0) [Finite {x : X // n • x = 0}] :
    d^2 ≤ Nat.card {x : X // n • x = 0} * finrank k R := by
  obtain ⟨S,_,_,_,_,_,p,law,power,rr⟩ := h
  have : IsLocalRing R :=
    local_of_single_point (k := k) ⟨fun f g => ι.injective ((zero f).trans (zero g).symm)⟩
  let j := fun f : S →ₐ[k] k => (⟨p f,(power f).symm.trans (zero _)⟩ : {x : X // n • x = 0})
  have inj : Function.Injective j := fun _ _ e => p.injective (congrArg Subtype.val e)
  have := Finite.of_injective _ inj
  have := law.unramified odd
  rw [rr]
  exact (unramified_bound (R := R) (k := k) (S := S)).trans
    (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective j inj))

end
end ACSP.Inversion
