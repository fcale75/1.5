import ACSP.ThetaCommutator
import ACSP.OddThetaAction

/-! # Moving a power between the two arguments of a theta commutator -/
namespace ACSP.Inversion
noncomputable section
variable {k Z : Type} [Field k] [AddCommGroup Z] [Module k Z]

namespace ThetaExtension
variable {T K : Type} [Group T] [Group K] (E : ThetaExtension k T K)

theorem shift_power {g h : T} {a : kˣ} (eq : g*h = E.scalar a * (h*g)) (m : ℕ) :
    g^m*h = E.scalar (a^m) * (h*g^m) ∧ g*h^m = E.scalar (a^m) * (h^m*g) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ g,pow_succ h,pow_succ a]
    refine ⟨?_,E.scalar_product ih.2 eq⟩
    rw [mul_assoc,eq,← mul_assoc,(E.central a _).symm.eq,mul_assoc,
      ← mul_assoc (g^n),ih.1,mul_comm (a^n) a,map_mul]
    simp only [mul_assoc]

end ThetaExtension

namespace OddLevel
variable {D U : OddLevel k Z} {a : kˣ}

theorem one_pair {x y : U.K} {g h : U.T}
    (gx : U.E.q g = x) (hy : U.E.q h = y)
    (eq : g*h = U.E.scalar a * (h*g)) : U.Pairing x y a := by
  intro s t hs ht
  have rel := U.E.scalar_change eq (ht.trans hy.symm)
  obtain ⟨c,rfl⟩ := U.E.compare (hs.trans gx.symm)
  rw [mul_assoc,rel,← mul_assoc,(U.E.central c _).eq,mul_assoc,
    ← mul_assoc (U.E.scalar c) t,(U.E.central c t).eq,mul_assoc]

theorem move_power {x y : U.K} (cm : Commute x y) (m : ℕ)
    (h : U.Pairing x (y^m) a) : U.Pairing (x^m) y a := by
  obtain ⟨g,hg⟩ := U.S.onto x
  obtain ⟨t,ht⟩ := U.S.onto y
  obtain ⟨b,hb⟩ := U.E.commutes_up_to (x := g) (y := t) (by rw [hg,ht]; exact cm)
  have e := U.E.shift_power hb m
  have v := h g (t^m) hg (by rw [map_pow,ht])
  rw [U.E.scalar_unique v e.2]
  exact one_pair (by rw [map_pow,hg]) ht e.1

theorem Pull.pairing_down {f : Z →ₗ[k] Z} (P : D.Pull U f)
    (diag : ∀ a, (D.E.scalar a,U.E.scalar a) ∈ P.graph.graph)
    {x y : D.K} {u v : U.K} (cm : Commute x y)
    (hx : P.graph.Over x u) (hy : P.graph.Over y v)
    (h : U.Pairing u v a) : D.Pairing x y a := by
  intro g t hg ht
  obtain ⟨r,hr,gr⟩ := hx g hg
  obtain ⟨s,hs,ts⟩ := hy t ht
  obtain ⟨b,hb⟩ := D.E.commutes_up_to (x := g) (y := t) (by rw [hg,ht]; exact cm)
  have m : (g*t,r*s) ∈ P.graph.graph := P.graph.graph.mul_mem gr ts
  have n : (D.E.scalar b * (t*g),U.E.scalar b * (s*r)) ∈ P.graph.graph :=
    P.graph.graph.mul_mem (diag b) (P.graph.graph.mul_mem ts gr)
  rw [← hb] at n
  have e := P.graph.unique _ _ _ m n (by rw [h r s hr hs,map_mul,map_mul _ (U.E.scalar b),
    (U.E.exactness _).mpr ⟨a,rfl⟩,(U.E.exactness _).mpr ⟨b,rfl⟩])
  rw [U.E.scalar_unique (h r s hr hs) e,hb]

end OddLevel
end
end ACSP.Inversion
