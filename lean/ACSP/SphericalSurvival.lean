import ACSP.SphericalAffine

/-! # Survival of a spherical eigenvector in the upper unipotent coinvariants -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil Filter
noncomputable section
variable {P k X : Type} [Field P] [Field k] [AddCommGroup X] [Module k X]
    {O : Subring P} (ρ : GL (Fin 2) P →* X ≃ₗ[k] X)

def differences : Submodule k X :=
  Submodule.span k (Set.range fun p : P × X => ρ (shear p.1) p.2 - p.2)

def invariant (f : X →ₗ[k] k) : Prop :=
  ∀ t : P, ∀ y, f (ρ (shear t) y) = f y

theorem backwards {T : Module.End k X} {x : X} {a d : k} (nd : d ≠ 0)
    (rec : (T^2) x + d • x = a • T x) (l : X →ₗ[k] k)
    (ev : ∀ᶠ n : ℕ in atTop, l ((T^n) x) = 0) : l x = 0 := by
  obtain ⟨n,h⟩ := eventually_atTop.1 ev
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    apply ih
    intro m hm
    have eq := congrArg (fun y => l ((T^m) y)) rec
    change l ((T^m) ((T^2) x + d • x)) = l ((T^m) (a • T x)) at eq
    rw [map_add,map_smul,map_smul,← Module.End.mul_apply,← pow_add,
      ← Module.End.mul_apply,← pow_succ,map_add,map_smul,map_smul,
      h (m+2) (by omega),h (m+1) (by omega),zero_add,smul_zero] at eq
    exact (smul_eq_zero.mp eq).resolve_left nd


variable {κ : Type} [Fintype κ] (π : Pˣ) (b : κ → O)
local notation "z" => GeneralLinearGroup.scalar (Fin 2) π

theorem eventually_zero (small : ∀ t, ∀ᶠ n : ℕ in atTop, π.val^n*t ∈ O)
    (l : X →ₗ[k] k) (hl : ∀ t ∈ O, ∀ y, l (ρ (shear t) y) = l y)
    (x : X) (hx : x ∈ differences ρ) :
    ∀ᶠ n : ℕ in atTop, l ((affinePart ρ π b ^ n) x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨t,u⟩,rfl⟩ := hy
    filter_upwards [small t] with n hn
    rw [map_sub,affine_power,map_sub,hl _ hn,sub_self]
  | zero => simp
  | add y w _ _ hy hw =>
    filter_upwards [hy,hw] with n hn hm
    rw [map_add,map_add,hn,hm,zero_add]
  | smul c y _ hy =>
    filter_upwards [hy] with n hn
    rw [map_smul,map_smul,hn,smul_zero]

variable {ρ π b} {x : X} {a c : k}

theorem jacquet [Nonempty κ] [CharZero k]
    (fixed : ∀ g, integralGL O g → ρ g x = x)
    (eig : ∑ t : Option κ, ρ (rep b t * dilation π) x = a • x)
    (nc : c ≠ 0) (cent : ∀ y, ρ z y = c • y)
    (small : ∀ t, ∀ᶠ n : ℕ in atTop, π.val^n*t ∈ O)
    (l : X →ₗ[k] k) (nl : l x ≠ 0) (hl : ∀ t ∈ O, ∀ y, l (ρ (shear t) y) = l y) :
    ∃ f : X →ₗ[k] k, f x ≠ 0 ∧ invariant ρ f := by
  let Q := (differences ρ).mkQ
  have nq : Q x ≠ 0 := by
    intro h
    have hx := (Submodule.Quotient.mk_eq_zero _).mp h
    exact nl (backwards (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) nc)
      (affine_square fixed eig cent) l (eventually_zero ρ π b small l hl x hx))
  obtain ⟨p,hp⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k (Q x)).mp nq)
  refine ⟨p.comp Q,hp,fun t y => ?_⟩
  have diff : ρ (shear t) y - y ∈ differences ρ := Submodule.subset_span ⟨(t,y),rfl⟩
  have e : Q (ρ (shear t) y - y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr diff
  rw [map_sub,sub_eq_zero] at e
  exact congrArg p e

end
end ACSP.ClassSet.Neighbor
