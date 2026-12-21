import ACSP.SurfaceDeterminant
import ACSP.RationalUnitary

/-!
# Rational similitudes in a compact open level

Record the two characters of a rational similitude as finite ideles.
Their images lie in compact subgroups. At t one can make an independent
change of basis in each of the linear factors. Only one of these
factors is needed to prove faithfulness and to read the determinant.
-/
namespace ACSP.Picard.Sim
open Matrix Shear FiniteIdeles NumberField
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {t q : ℕ} [Fact t.Prime] {I K : Type} [Field K]

def atSplit (σ : I → K →+* ℚ_[t]) (C : I → GL (Fin 3) ℚ_[t]) :
    Pairs K →* GroupAt ℚ_[t] I where
  toFun x := (Units.map (algebraMap ℚ ℚ_[t]).toMonoidHom x.1,
    fun i => MulAut.conj (C i) (GeneralLinearGroup.map (σ i) x.2))
  map_one' := Prod.ext (map_one _) (funext fun i => by
    change MulAut.conj _ (GeneralLinearGroup.map _ 1) = 1
    rw [map_one,map_one])
  map_mul' x y := Prod.ext (map_mul _ _ _) (funext fun i => by
    change MulAut.conj _ (GeneralLinearGroup.map _ (x.2 * y.2)) = _
    rw [map_mul,map_mul]; rfl)

section
variable (σ : I → K →+* ℚ_[t]) (C : I → GL (Fin 3) ℚ_[t])

theorem atSplit_injective (i : I) : Function.Injective (atSplit σ C) := by
  intro x y h
  refine Prod.ext (Units.ext ((algebraMap ℚ ℚ_[t]).injective
    (congrArg (fun z => z.1.val) h))) (Units.ext ?_)
  have e : GeneralLinearGroup.map (σ i) x.2 = GeneralLinearGroup.map (σ i) y.2 :=
    (MulAut.conj (C i)).injective (congrArg (fun z => z.2 i) h)
  exact Matrix.ext fun j k => (σ i).injective (congrArg (fun z => z.val j k) e)

theorem atSplit_det (x : Pairs K) (i : I) :
    ((atSplit σ C x).2 i).val.det = σ i x.2.val.det := by
  let A := GeneralLinearGroup.map (σ i) x.2
  change (GeneralLinearGroup.det (C i * A * (C i)⁻¹)).val = _
  rw [map_mul,map_mul,map_inv,mul_comm _ (GeneralLinearGroup.det A),
    mul_assoc,mul_inv_cancel,mul_one]
  exact (RingHom.map_det (σ i) x.2.val).symm

end

variable {Γ : Type} [Group Γ] [NumberField K]

def CompactValues (f : Γ →* Kˣ) : Prop :=
  ∃ U : Subgroup 𝔸ᶠ[K]ˣ, IsCompact (U : Set 𝔸ᶠ[K]ˣ) ∧ ∀ γ, (FiniteIdeles.data K).δ (f γ) ∈ U

theorem CompactValues.integral {f : Γ →* Kˣ} (h : CompactValues f) (γ : Γ) :
    IsIntegral ℤ (f γ).val := by
  obtain ⟨U,cp,hU⟩ := h
  exact compact_integral (MonoidHom.id _) continuous_id cp ⟨_,hU γ,rfl⟩

theorem compact_values {A : Type} [Group A] [TopologicalSpace A] (U : Subgroup A)
    (cp : IsCompact (U : Set A)) (ν : A →* 𝔸ᶠ[K]ˣ) (ct : Continuous ν)
    {f : Γ →* Kˣ} (mem : ∀ γ, (FiniteIdeles.data K).δ (f γ) ∈ U.map ν) :
    CompactValues f := ⟨U.map ν,cp.image ct,mem⟩

section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

structure ComponentGroup (G : Mat E) (L : Subgroup (Pairs E)) (q : ℕ)
    (σ : I → E →+* ℚ_[t]) (C : I → GL (Fin 3) ℚ_[t]) : Prop where
  form : ∀ x ∈ L, x.2.valᵀ * G * (starRingEnd E).mapMatrix x.2.val =
    (algebraMap ℚ E x.1.val) • G
  multiplier : CompactValues ((MonoidHom.fst ℚˣ _).comp L.subtype)
  determinant : CompactValues (GeneralLinearGroup.det.comp ((MonoidHom.snd _ _).comp L.subtype))
  deep : ∀ x ∈ L, Deep q (atSplit σ C x)

namespace ComponentGroup
variable {G : Mat (QuadraticAlgebra F a 0)} {L : Subgroup (Pairs (QuadraticAlgebra F a 0))}
    {σ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]} {C : I → GL (Fin 3) ℚ_[t]}
    (S : ComponentGroup G L q σ C)

include S in
theorem principal_level {x : Pairs E} (hx : x ∈ L) :
    x.1 = 1 ∧ atSplit σ C x ∈ P t I (2*q+1) :=
  (S.deep x hx).multiplier (S.multiplier.integral ⟨x,hx⟩)
    (S.multiplier.integral (⟨x,hx⟩ : L)⁻¹) rfl

include S in
theorem torsion_free (i : I) (x : L) (hx : IsOfFinOrder x) : x = 1 := by
  obtain ⟨n,pos,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have fin : (atSplit σ C x.val)^n = 1 := by
    rw [← map_pow,← Subgroup.coe_pow,h,Subgroup.coe_one,map_one]
  exact Subtype.ext (atSplit_injective σ C i
    ((principal_torsion (S.principal_level x.property).2 pos fin).trans (map_one _).symm))

include S in
theorem special [IsTotallyReal F] (i : I) (ha : ∀ τ : F →+* ℝ, τ a < 0) (nd : G.det ≠ 0)
    {x : Pairs E} (hx : x ∈ L) :
    x.1 = 1 ∧ x.2.val.det = 1 ∧ x.2.valᵀ * G * (starRingEnd E).mapMatrix x.2.val = G := by
  obtain ⟨one,deep⟩ := S.principal_level hx
  have e := S.form x hx
  rw [one,Units.val_one,map_one,one_smul] at e
  exact ⟨one,Deep.determinant deep ha nd e (S.determinant.integral ⟨x,hx⟩)
    i (σ i) (atSplit_det σ C x i),e⟩

end ComponentGroup
end

end
end ACSP.Picard.Sim
