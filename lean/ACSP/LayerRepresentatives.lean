import ACSP.CentralLayer

/-!
# Representatives of the principal layer

The actual matrices multiply with the error term bXY. Multiplying
both candidates on the left by the representative of −X proves
independence of lifts without an inverse expansion.
-/
namespace ACSP.Balls
open Matrix ClassSet Sp.Line
noncomputable section
variable {A T k : Type} [Group A] [Group T] [TopologicalSpace T]
    [Field k] {Δ : Subgroup T} {e : T →* A} {U : Subgroup A}
    {v : OddPlace T k Δ} {m : ℕ}

def OddPlace.depth (v : OddPlace T k Δ) (m : ℕ) : v.O := (⟨_,v.int⟩ : v.O)^(2*m+1)

structure PrincipalMatrices (e : T →* A) (U : Subgroup A) (v : OddPlace T k Δ) (m : ℕ) where
  units : ∀ a, v.red a ≠ 0 → IsUnit a
  zero : v.red ⟨_,v.int⟩ = 0
  two : (2:v.F) ≠ 0
  p : Matrix (Fin 2) (Fin 2) v.O → A
  norm : ∀ X, p X ∈ Subgroup.normalizer (U : Set A)
  mul : ∀ X Y, p X * p Y = p (X + Y + v.depth m • (X*Y))
  next : ∀ X, X.map v.red = 0 → p X ∈ U
  scalar : ∀ s : v.O, p (s • (1 : Matrix (Fin 2) (Fin 2) v.O)) ∈ U
  onSL : ∀ X g, v.Level m X g → p X = e (v.i g)

namespace PrincipalMatrices
variable (A₀ : PrincipalMatrices e U v m)

def prod (v : OddPlace T k Δ) (m : ℕ) (X Y : Matrix (Fin 2) (Fin 2) v.O) :=
  X + Y + v.depth m • (X*Y)

include A₀ in
theorem product (X Y : Matrix (Fin 2) (Fin 2) v.O) :
    v.red.mapMatrix (prod v m X Y) = v.red.mapMatrix X + v.red.mapMatrix Y := by
  have zero : v.red (v.depth m) = 0 := by
    rw [OddPlace.depth,map_pow,A₀.zero,zero_pow (Nat.succ_ne_zero _)]
  have h : v.red.mapMatrix (v.depth m • (X*Y)) = 0 := by
    ext i j
    change v.red (v.depth m * (X*Y) i j) = 0
    rw [map_mul,zero,zero_mul]
  rw [prod,map_add,h,add_zero,map_add]

theorem same {X Y : Matrix (Fin 2) (Fin 2) v.O}
    (eq : v.red.mapMatrix X = v.red.mapMatrix Y) : (A₀.p X)⁻¹ * A₀.p Y ∈ U := by
  have first (Z) (h : v.red.mapMatrix X = v.red.mapMatrix Z) :
      A₀.p (-X) * A₀.p Z ∈ U := by
    rw [A₀.mul]
    apply A₀.next
    change v.red.mapMatrix (prod v m (-X) Z) = 0
    rw [A₀.product,map_neg,h,neg_add_cancel]
  simpa using U.mul_mem (U.inv_mem (first X rfl)) (first Y eq)

theorem representatives :
    ∃ L : Layer e U v m, ∀ X, (L.p (X.map v.red))⁻¹ * A₀.p X ∈ U := by
  have surj (X : Matrix (Fin 2) (Fin 2) v.F) : ∃ Y, v.red.mapMatrix Y = X := by
    choose a ha using v.onto
    exact ⟨X.map a,Matrix.ext fun i j => ha _⟩
  choose f hf using surj
  let L : Layer e U v m := {
    units := A₀.units
    zero := A₀.zero
    two := A₀.two
    p := fun X => A₀.p (f X)
    norm := fun _ => A₀.norm _
    add := by
      intro X Y
      rw [A₀.mul]
      apply A₀.same
      change _ = v.red.mapMatrix (prod v m (f X) (f Y))
      rw [hf,A₀.product,hf,hf]
    center := by
      intro s
      obtain ⟨a,rfl⟩ := v.onto s
      have h : v.red.mapMatrix (a • (1 : Matrix (Fin 2) (Fin 2) v.O)) =
          (v.red a) • (1 : Matrix (Fin 2) (Fin 2) v.F) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [one_apply]
      simpa using U.mul_mem (A₀.scalar a) (A₀.same (h.trans (hf _).symm))
    agree := by
      intro X g hg
      rw [← A₀.onSL X g hg]
      exact A₀.same (hf _) }
  exact ⟨L,fun X => A₀.same (hf _)⟩

end PrincipalMatrices
end
end ACSP.Balls
