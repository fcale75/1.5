import ACSP.SliceQuotient

/-!
# A genuine action of the complementary symplectic group

At a nonzero rank-one frequency take the quotient defined by any
one of its nonzero functionals. Its kernel is invariant under upper
shears by the rank bound. The existence of individual intertwiners
makes the simultaneous stabilizer normal, so the full group acts.
-/
namespace ACSP.Sp.Jacobi
open Matrix Shear Weil Frequency Slices Intertwining
open scoped Matrix
noncomputable section
variable {P k V : Type} [NontriviallyNormedField P] [CharZero P] [Field k]
    [AddCommGroup V] [Module k V] {ψ : P → kˣ} {O : Subring P}
    {D : CharacterData ψ} {ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V} {c : Pˣ}

variable [IsAlgClosed k] [ProperSpace P]

theorem descent (R : SmallRank D ρ) (A : Parameter.Base O ψ)
    {f : V →ₗ[k] S k P} (hf : Compatible ρ D c f) (sur : Function.Surjective f) :
    ∃ ω : GroupSp (Fin 2) P →* S k P ≃ₗ[k] S k P, ∀ g x, f (ρ (complement P g) x) = ω g (f x) := by
  refine quotient_action (ρ.comp (complement P))
    (fun q : Four P × P => ρ (element q.1 q.2))
    (fun q => schrodinger D.lc c.val q.1 q.2) ?_ normal_generation ?_ hf sur
  · intro g
    obtain ⟨T,hT⟩ := A.transport D.lc c g
    refine ⟨T,?_⟩
    rintro ⟨m,t⟩
    refine ⟨(act g m,t),?_,hT m t⟩
    change ρ (complement P g) * ρ (element m t) = ρ (element (act g m) t) * ρ (complement P g)
    rw [← map_mul,normalize,map_mul]
  rintro _ ⟨B,h,rfl⟩ F hF x
  have e (z) := upper_formula R (c := c) (f := F) hF B h x z
  change F (ρ (complement P (upper B h)) x) = 0 ↔ F x = 0
  constructor
  · intro hz
    apply Subtype.ext
    funext z
    have v := e z
    rw [hz,Submodule.coe_zero,Pi.zero_apply] at v
    exact (mul_eq_zero.mp v.symm).resolve_left (Units.ne_zero _)
  intro hz
  apply Subtype.ext
  funext z
  rw [e,hz,Submodule.coe_zero,Pi.zero_apply,mul_zero]

theorem genuine (R : SmallRank D ρ) (A : Parameter.Base O ψ)
    {x : V} (occ : freq D.add ρ (point c.val (first P)) x) :
    ∃ ω : GroupSp (Fin 2) P →* S k P ≃ₗ[k] S k P,
      Parameter.Covariant (A.lc (2*c.val)) ω ∧
      ∀ B : Matrix (Fin 2) (Fin 2) P, ∀ h : B.IsSymm, ∀ y z,
        (ω (upper B h) y).val z = (ψ (c.val * (z ⬝ᵥ B *ᵥ z)) : k) * y.val z := by
  obtain ⟨f,hf,sur⟩ := quotient R A (c := c) occ
  obtain ⟨ω,eq⟩ := descent R A hf sur
  have resp (m t v) : f (ρ (element m t) v) = schrodinger D.lc c.val m t (f v) := hf (m,t) v
  refine ⟨ω,?_,?_⟩
  · intro g m t
    have e (w) : schrodinger D.lc c.val w (2*t) = Parameter.S (A.lc (2*c.val)) w t := by
      rw [A.compare D.lc c,mul_div_cancel_left₀ _ two_ne_zero]
    apply LinearEquiv.ext
    intro y
    obtain ⟨v,rfl⟩ := sur y
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,← e,← e,← resp,← eq,← eq,← resp,
      ← LinearEquiv.mul_apply,← map_mul,normalize,map_mul,LinearEquiv.mul_apply]
  intro B h y z
  obtain ⟨v,rfl⟩ := sur y
  rw [← eq,upper_formula R hf]

end
end ACSP.Sp.Jacobi
