import ACSP.HurwitzOppositeSimple
import ACSP.HurwitzAxisPair

/-!
# The obstruction from the opposite finite Fourier models

The Fourier transforms may use different additive characters on
the two sides. Their relation enters through the invariant pairing.
-/
namespace ACSP.Hurwitz.FixedLine
open Module Inflation
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "F" => ZMod 3
variable (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ t, ψ t ≠ 1)


variable [CharP k 2] {Y : Type} [AddCommGroup Y] [Module k Y]
    (τ : G →* (S F k) ≃ₗ[k] (S F k)) (α : G →* Y ≃ₗ[k] Y) (D : Paired τ α)
    (w : Fin 3 → G) (e : G → S F k) (gen : Generates τ e)
    (act : ∀ i v, (τ (w i) v).val = partialFourier ψ i v.val)
    (ev : ∀ i, (e (w i)).val = partialFourier ψ i (delta F k) - delta F k)
    (φ : F → kˣ) (sum : ∀ a b, φ (a+b) = φ a * φ b)
    (opp : ∀ i, D.Ω (w i) (delta F k) = partialFourier φ i (delta F k))

include add nt gen act ev sum opp in
theorem fourier_axes : Nonempty (Axes τ α w) := by
  have two : (2 : F) ≠ 0 := by decide
  have val (i : Fin 3) : axisEval i (e (w i)) = 1 := by
    change (e (w i)).val (axisPoint i) = 1
    rw [ev]
    exact axis_mass ψ add i
  have ne : opposite τ α D two ≠ 0 := by
    intro z
    have q : axisEval (k := k) 0 = 0 :=
      opposite_injective τ α D two (by rw [z]; rfl)
    have h := val 0
    rw [q,LinearMap.zero_apply] at h
    exact zero_ne_one h
  refine ⟨⟨opposite τ α D two,ne,opposite_equivariant τ α D two,axisEval,?_,D.mass,?_,
    e,val,gen⟩⟩
  · intro i
    apply LinearMap.ext
    intro v
    change (τ (w i) v).val (axisPoint i) = v.val (axisPoint i)
    rw [act,axis_invariant ψ add nt]
  intro i
  apply D.inj
  have point : axisEval (k := k) i = dot (Pi.single (axisPoint i) 1) :=
    LinearMap.ext fun v => (dot_single (axisPoint i) v).symm
  rw [map_sub,D.act,D.origin,opp,point,opposite_dot,axis_pair φ sum]

end
end ACSP.Hurwitz.FixedLine
