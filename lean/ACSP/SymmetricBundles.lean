import ACSP.HamiltonCurve

/-!
# Two consequences of the choice of the curve and level

A symmetric line bundle on A is determined by its associated
homomorphism if the dual of A has no rational points of order two.
The congruence over two fixes the kernel on points over every test
algebra, including the coordinate algebra and its tensor square.
-/
namespace ACSP.Inversion
noncomputable section
namespace HamiltonCurve

variable {k A I P H : Type} [Field k] [CharP k 2] [AddCommGroup A]
    [AddCommGroup P] [AddCommGroup H]

/-- P denotes line bundle classes, H homomorphisms to the dual,
and A the rational points of the dual. On the kernel of λ, pullback
by inversion is negation. -/
structure PicardData (P H A : Type) [AddCommGroup P] [AddCommGroup H] [AddCommGroup A] where
  polar : P →+ H
  inv : P →+ P
  alg : A →+ P
  inj : Function.Injective alg
  ker : ∀ L, polar L = 0 → ∃ a, alg a = L
  negate : ∀ a, inv (alg a) = alg (-a)

theorem PicardData.unique (D : PicardData P H A) (q : OddIsogeny k I A)
    {L M : P} (s : D.inv L = L) (t : D.inv M = M)
    (h : D.polar L = D.polar M) : L = M := by
  obtain ⟨a,ha⟩ := D.ker (L-M) (by rw [map_sub, h, sub_self])
  have e : -a = a := D.inj (by rw [← D.negate, ha, map_sub, s, t])
  have z := q.no_two a (by simpa only [e] using neg_add_cancel a)
  exact sub_eq_zero.mp (by rw [← ha, z, map_zero])

theorem PicardData.preserve (D : PicardData P H A) (q : OddIsogeny k I A)
    (g : P →+ P) (comm : ∀ L, D.inv (g L) = g (D.inv L)) {M : P}
    (symm : D.inv M = M) (invariant : D.polar (g M) = D.polar M) :
    g M = M :=
  D.unique q (by rw [comm, symm]) symm invariant

end HamiltonCurve

namespace ThetaExtension
variable {R T K A : Type} [CommRing R] [Group T] [Group K] [AddCommGroup A]

theorem fixes_kernel (c : ℕ) {g : AddMonoid.End A}
    (level : ∃ u : AddMonoid.End A, g = 1 + (2^c : ℕ) • u)
    (x : A) (kill : (2^c : ℕ) • x = 0) : g x = x := by
  obtain ⟨u,rfl⟩ := level
  change x + (2^c : ℕ) • u x = x
  rw [← map_nsmul, kill, map_zero, add_zero]

def ofCongruence (E : ThetaExtension R T K) (α : T →* T)
    (fix : ∀ r, α (E.scalar r) = E.scalar r)
    (c : ℕ) (g : AddMonoid.End A) (level : ∃ u : AddMonoid.End A, g = 1 + (2^c : ℕ) • u)
    (ι : K ↪ A) (kill : ∀ x, (2^c : ℕ) • ι x = 0)
    (over : ∀ x, ι (E.q (α x)) = g (ι (E.q x))) : E.OverIdentity where
  act := α
  fix := fix
  over x := ι.injective ((over x).trans (fixes_kernel c level _ (kill _)))

end ThetaExtension
end
end ACSP.Inversion
