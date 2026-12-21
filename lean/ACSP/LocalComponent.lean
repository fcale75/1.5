import ACSP.TwoQuotient
import ACSP.FullSystem

/-!
# Transport of the trace character to an irreducible local component

The map from translates of the form to the local component is only
used on the cyclic span of the form. The integral change of basis
is obtained by lifting the residue matrix entry by entry.
-/
namespace ACSP.Balls
open Matrix Picard Picard.GLTwo ClassSet OddDivision DoubleCoset
open scoped Matrix
noncomputable section

variable {T A k K V : Type} [Group T] [TopologicalSpace T] [Group A]
    [Field k] [NormedField K] [IsUltrametricDist K] [AddCommGroup V] [Module K V]
    {Δ : Subgroup T} {Γ U : Subgroup A} {v : OddPlace T k Δ}
    {m : ℕ} {inc : GL (Fin 2) v.P →* A} {σ : order K →+* k}
    {z : Classes Γ U → K} {e : T →* A}
    {ρ : GL (Fin 2) v.P →* V ≃ₗ[K] V} {x : V}

def LocalFactor (z : Classes Γ U → K) (inc : GL (Fin 2) v.P →* A)
    (ρ : GL (Fin 2) v.P →* V ≃ₗ[K] V) (x : V) : Prop :=
  ∃ L : (A → K) →ₗ[K] V, ∀ h, L (right K (inc h) (z ∘ mk Γ U)) = ρ h x

omit [IsUltrametricDist K] in
theorem LocalFactor.eigen (F : LocalFactor (v := v) z inc ρ x) {h : GL (Fin 2) v.P}
    (norm : inc h ∈ Subgroup.normalizer (U : Set A)) {a : K}
    (eq : ClassSet.translate K Γ U (inc h) z = a • z) : ρ h x = a • x := by
  obtain ⟨L,hL⟩ := F
  have gen := hL 1
  rw [map_one,map_one] at gen
  have hx : L (z ∘ mk Γ U) = x := by
    have f : right K (1:A) (z ∘ mk Γ U) = z ∘ mk Γ U := by
      funext t
      exact congrArg (z ∘ mk Γ U) (mul_one t)
    rw [f] at gen
    exact gen
  have func : right K (inc h) (z ∘ mk Γ U) = a • (z ∘ mk Γ U) := by
    funext t
    exact (translate_apply norm z t).symm.trans (congrFun eq (mk Γ U t))
  rw [← hL,func,map_smul,hx]

theorem OddPlace.lift_basis (v : OddPlace T k Δ) (units : ∀ a, v.red a ≠ 0 → IsUnit a)
    (B : GL (Fin 2) v.F) : ∃ C : GL (Fin 2) v.O, GeneralLinearGroup.map v.red C = B := by
  choose a ha using v.onto
  let X := B.val.map a
  have h : v.red.mapMatrix X = B.val := Matrix.ext fun _ _ => ha _
  have unit : IsUnit X := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply units
    rw [RingHom.map_det,h]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit).ne_zero
  refine ⟨unit.unit,Units.ext ?_⟩
  change v.red.mapMatrix unit.unit.val = B.val
  rw [IsUnit.unit_spec,h]

theorem FullCharacter.component (c : FullCharacter z v m inc σ)
    (D : AtLevel e U v m inc) (F : LocalFactor (v := v) z inc ρ x) (nx : x ≠ 0) :
    ∃ (y : V) (d : Fin 2 → v.F), y ≠ 0 ∧ Function.Injective d ∧
      ∀ (h : GL (Fin 2) v.P) X, h.val = entry (v.depth m) X →
        ρ h y = (c.φ (trace (Matrix.diagonal d * v.red.mapMatrix X)) : K) • y := by
  obtain ⟨d,B,reg,act⟩ := c.diagonal
  obtain ⟨C,hC⟩ := v.lift_basis D.matrices.units B
  let t := integral v.O C
  refine ⟨ρ t⁻¹ x,d,(map_ne_zero_iff _ (ρ t⁻¹).injective).mpr nx,reg,?_⟩
  intro h X hx
  let Y := C.val * X * C.inv
  have he : (t * h * t⁻¹).val = entry (v.depth m) Y := by
    have a := GLTwo.conjugate hx C⁻¹
    rw [map_inv,inv_inv] at a
    exact a
  have red : Y.map v.red = B.val * v.red.mapMatrix X * B.inv := by
    change v.red.mapMatrix (C.val * X * C.inv) = _
    rw [map_mul,map_mul,← hC]
    rfl
  have norm : inc (t * h * t⁻¹) ∈ Subgroup.normalizer (U : Set A) := by
    rw [← D.realize _ _ he]
    exact D.matrices.norm _
  have e₁ := F.eigen norm (act _ Y _ he red)
  apply (ρ t).injective
  rw [← LinearEquiv.mul_apply,← map_mul,← LinearEquiv.mul_apply,← map_mul,e₁,
    map_smul,← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
  rfl

end
end ACSP.Balls
