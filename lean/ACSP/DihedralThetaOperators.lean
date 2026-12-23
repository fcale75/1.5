import ACSP.DihedralDeckTranslates

/-! # Lifting automorphisms using uniqueness over a translation

A lift is determined by its translation and its effect on even one
nonzero cohomology class. Thus pointwise existence of conjugates gives
a homomorphism, and commuting symmetries have commuting lifts.
-/
namespace ACSP.Arithmetic.Dihedral
open Inversion
noncomputable section
variable {k V T M : Type} [Field k] [AddCommGroup V] [Module k V] [Group T] [AddCommGroup M]

structure ThetaOperators (k V T M : Type) [Field k] [AddCommGroup V] [Module k V]
    [Group T] [AddCommGroup M] where
  E : ThetaExtension k T (Multiplicative M)
  onto : Function.Surjective E.q
  op : T →* V ≃ₗ[k] V
  scalar : ∀ a w, op (E.scalar a) w = a.val • w

namespace ThetaOperators
variable (D : ThetaOperators k V T M)

theorem unique {x y : T} (same : D.E.q x = D.E.q y) {v : V} (nz : v ≠ 0)
    (h : D.op x v = D.op y v) : x = y := by
  obtain ⟨a,rfl⟩ := D.E.compare same
  rw [map_mul,LinearEquiv.mul_apply,D.scalar] at h
  have ne := (D.op y).map_ne_zero_iff.mpr nz
  have eq : a = 1 := Units.ext (smul_left_injective k ne (h.trans (one_smul k _).symm))
  rw [eq,map_one,one_mul]

def transports (g : V ≃ₗ[k] V) (u : M →+ M) : Prop :=
  ∀ x : T, ∃ y : T, D.E.q y = .ofAdd (u (D.E.q x).toAdd) ∧
    ∀ v : V, g (D.op x v) = D.op y (g v)

variable {D} {g h : V ≃ₗ[k] V} {u w : M →+ M}
namespace transports
variable (a : D.transports g u) [Nontrivial V]

def act (a : D.transports g u) : T →* T where
  toFun x := (a x).choose
  map_one' := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    refine D.unique ?_ (g.map_ne_zero_iff.mpr hv) ?_
    · rw [(a 1).choose_spec.1,map_one,show (1 : Multiplicative M).toAdd = 0 from rfl,map_zero]
      rfl
    rw [← (a 1).choose_spec.2,map_one]
    rfl
  map_mul' x y := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    refine D.unique ?_ (g.map_ne_zero_iff.mpr hv) ?_
    · rw [(a (x*y)).choose_spec.1,map_mul D.E.q (a x).choose,(a x).choose_spec.1,
        (a y).choose_spec.1,map_mul,toAdd_mul,map_add,ofAdd_add]
    rw [← (a (x*y)).choose_spec.2,map_mul D.op (a x).choose,LinearEquiv.mul_apply,← (a y).choose_spec.2,
      ← (a x).choose_spec.2,map_mul,LinearEquiv.mul_apply]

theorem over (x : T) : D.E.q (a.act x) = .ofAdd (u (D.E.q x).toAdd) :=
  (a x).choose_spec.1

theorem apply (x : T) (v : V) : g (D.op x v) = D.op (a.act x) (g v) :=
  (a x).choose_spec.2 v

theorem scalars (c : kˣ) : a.act (D.E.scalar c) = D.E.scalar c := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  refine D.unique ?_ (g.map_ne_zero_iff.mpr hv) ?_
  · rw [a.over,(D.E.exactness _).mpr ⟨c,rfl⟩,show (1 : Multiplicative M).toAdd = 0 from rfl,
      map_zero]
    rfl
  rw [← a.apply,D.scalar,D.scalar,map_smul]

theorem commute (b : D.transports h w) (base : ∀ z, u (w z) = w (u z))
    (operators : ∀ v, g (h v) = h (g v)) (x : T) : a.act (b.act x) = b.act (a.act x) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  refine D.unique ?_ (g.map_ne_zero_iff.mpr (h.map_ne_zero_iff.mpr hv)) ?_
  · simp only [a.over,b.over,toAdd_ofAdd,base]
  rw [← a.apply,← b.apply,operators,operators,← b.apply,← a.apply]

end transports
end ThetaOperators
end
end ACSP.Arithmetic.Dihedral
