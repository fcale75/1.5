import ACSP.TraceFreeLift
import ACSP.ClassNeighbors

/-!
# The action of a full principal quotient on the class set

A representative p(X) acts by translation. The congruences below
express multiplication modulo the next level, triviality on scalars
and compatibility with the given norm-one embedding.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix DoubleCoset
noncomputable section
variable {A T k K : Type} [Group A] [Group T] [TopologicalSpace T]
    [Field k] [Field K] {Δ : Subgroup T} {e : T →* A} {Γ U : Subgroup A}
    {v : OddPlace T k Δ} {m : ℕ}

structure Layer (e : T →* A) (U : Subgroup A) (v : OddPlace T k Δ) (m : ℕ) where
  units : ∀ a, v.red a ≠ 0 → IsUnit a
  zero : v.red ⟨_,v.int⟩ = 0
  two : (2:v.F) ≠ 0
  p : Matrix (Fin 2) (Fin 2) v.F → A
  norm : ∀ X, p X ∈ Subgroup.normalizer (U : Set A)
  add : ∀ X Y, (p (X+Y))⁻¹ * (p X * p Y) ∈ U
  center : ∀ s : v.F, p (s • (1 : Matrix (Fin 2) (Fin 2) v.F)) ∈ U
  agree : ∀ X g, v.Level m X g → (p (X.map v.red))⁻¹ * e (v.i g) ∈ U

theorem equal_translate {a b : A} (h : a⁻¹*b ∈ U) (w : Classes Γ U → K) :
    ClassSet.translate K Γ U a w = ClassSet.translate K Γ U b w := by
  funext c
  change w (DoubleCoset.mk Γ U (c.out*a)) = w (DoubleCoset.mk Γ U (c.out*b))
  apply congrArg w
  apply DoubleCoset.eq.mpr
  exact ⟨1,Γ.one_mem,_,h,by simp [mul_assoc]⟩

namespace Layer
variable (L : Layer e U v m)

def act (X : Matrix (Fin 2) (Fin 2) v.F) :=
  ClassSet.translate K Γ U (L.p X)

theorem scalar (s : v.F) (w : Classes Γ U → K) :
    L.act (s • (1 : Matrix (Fin 2) (Fin 2) v.F)) w = w := by
  have h := equal_translate (a := 1) (b := L.p (s • (1 : Matrix (Fin 2) (Fin 2) v.F)))
    (by rw [inv_one,one_mul]; exact L.center _) w
  rw [act,← h]
  funext c
  change w (DoubleCoset.mk Γ U (c.out*1)) = w c
  rw [mul_one,out_eq']

theorem sum (X Y : Matrix (Fin 2) (Fin 2) v.F) (w : Classes Γ U → K) :
    L.act (X+Y) w = L.act X (L.act Y w) := by
  unfold act
  rw [equal_translate (L.add X Y)]
  funext c
  change w (DoubleCoset.mk Γ U (c.out * (L.p X * L.p Y))) =
    ClassSet.translate K Γ U (L.p Y) w (DoubleCoset.mk Γ U (c.out * L.p X))
  rw [translate_apply (L.norm Y),mul_assoc]

theorem reduce (w : Classes Γ U → K) {M : Matrix (Fin 2) (Fin 2) v.F} (tr : M.trace = 0)
    (X : Matrix (Fin 2) (Fin 2) v.F) :
    ∃ Y g, v.Level m Y g ∧ (M * Y.map v.red).trace = (M * X).trace ∧
      L.act X w = ClassSet.translate K Γ U (e (v.i g)) w := by
  obtain ⟨Y,g,s,h,eq,val⟩ := v.lift_layer m L.units L.zero L.two tr X
  refine ⟨Y,g,h,val,?_⟩
  rw [eq,L.sum,L.scalar]
  exact equal_translate (L.agree Y g h) w

end Layer
end
end ACSP.Balls
