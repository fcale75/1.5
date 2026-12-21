import ACSP.TwoEvaluation
import ACSP.LocalRatio

/-!
# The quotient of the two inducing characters

The residue character is prescribed in advance, since its reduction
must agree with the character on the original product of forms.
-/
namespace ACSP.Picard.GLTwo
open Matrix Filter Topology Weil
open scoped Matrix
noncomputable section

variable {F K V : Type} [Field F] [NormedField K] [AddCommGroup V] [Module K V]
    {O : Subring F} {p m : ℕ} [Fact p.Prime] {r : O →+* ZMod p}
    {φ : ZMod p → Kˣ} {d : Fin 2 → ZMod p} {ρ : GL (Fin 2) F →* V ≃ₗ[K] V} {x : V}

def quotient (χ : (Fin 2 → Fˣ) →* Kˣ) : Fˣ →* Kˣ :=
  χ.comp (coordinate 0) / χ.comp (coordinate 1)

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [CompactSpace O]
    [TotallyDisconnectedSpace F] [IsAlgClosed K] [CharZero K]

omit [TotallyDisconnectedSpace F] [CharZero K] in
theorem prescribed_conductor (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (units : ∀ a, r a ≠ 0 → IsUnit a) (kernel : ∀ a, r a = 0 → (p:O) ∣ a)
    (nz : (p:F) ≠ 0) (add : ∀ a b, φ (a+b) = φ a * φ b) (nt : ∃ a, φ a ≠ 1) :
    ∃ ψ : F → Kˣ, Conductor (p:O) r ψ φ := by
  let χ : ZMod p →+ Additive Kˣ :=
    { toFun := fun x => Additive.ofMul (φ x)
      map_zero' := by rw [Duality.zero add]; rfl
      map_add' := by intro a b; rw [add]; rfl }
  have inj : Function.Injective χ := fun _ _ e => injective add nt (congrArg Additive.toMul e)
  exact conductor_for val units kernel (by rw [Subring.coe_natCast]; exact nz)
    (by rw [map_natCast,ZMod.natCast_self]) χ inj

theorem series_for (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (units : ∀ a, r a ≠ 0 → IsUnit a) (kernel : ∀ a, r a = 0 → (p:O) ∣ a)
    (nz : (p:F) ≠ 0) (lim : Tendsto (fun n : ℕ => (p:F)^n) atTop (𝓝 0))
    {S : Set Fˣ} (cp : IsCompact S) (one : 1 ∈ S) (gen : Submonoid.closure S = ⊤)
    (add : ∀ a b, φ (a+b) = φ a * φ b) (nt : ∃ a, φ a ≠ 1)
    (sm : ∀ v, IsLocallyConstant (fun g => ρ g v))
    (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤)
    (nx : x ≠ 0) (reg : Function.Injective d) (act : Layer m r φ d ρ x) :
    ∃ B : Series O ρ x, ∃ a b : ZMod p, a ≠ b ∧
      TwoLines.InducingRatio p (2*m) φ a b (quotient B.χ) := by
  obtain ⟨ψ,H⟩ := prescribed_conductor val units kernel nz add nt
  obtain ⟨B⟩ := series H val lim cp one gen sm irr nx reg act
  obtain ⟨σ,hσ⟩ := parameters B act add nt reg
  refine ⟨B,d (σ 0),d (σ 1),reg.ne (σ.injective.ne (by decide)),?_⟩
  intro s u eq
  exact congrArg₂ (· / ·) (hσ 0 s u eq) (hσ 1 s u eq)

end
end ACSP.Picard.GLTwo
