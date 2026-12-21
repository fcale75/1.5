import ACSP.GeneralProper

/-! # A fixed arithmetic subgroup for the unitary surface -/
namespace ACSP.Picard.Sim
open Matrix Shear NumberField IsDedekindDomain Auxiliary QuasiSplit Transport
open scoped Matrix
noncomputable section

/-- Special unitary matrices preserving the full lattice over the ring of integers. -/
def integralSpecial {L : Type} [Field L] [StarRing L] [Algebra ℚ L]
    (H : Mat L) : Subgroup (GU H) :=
  let π := (MonoidHom.snd ℚˣ (GL (Fin 3) L)).comp (GU H).subtype
  ((MonoidHom.fst ℚˣ _).comp (GU H).subtype).ker ⊓
    (GeneralLinearGroup.det.comp π).ker ⊓
    ((integralClosure ℤ L).toSubring.matrix (n := Fin 3)).toSubmonoid.units.comap π

variable {F I T : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] [Group T] {t : ℕ} [Fact t.Prime]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {H : GL (Fin 3) (QuadraticAlgebra F a 0)} {δ : GU H.val →* T}
    {U : Subgroup T} {σ : I → QuadraticAlgebra F a 0 →+* ℚ_[t]} [Finite I]

theorem IntegralAway.subgroup_integral [IsTotallyReal F] [Nonempty I]
    (h : IntegralAway t δ U) (cov : Covers σ) (ha : ∀ τ : F →+* ℝ, τ a < 0) :
    ∃ n : ℕ, (U.prod (fullLevel t I n)).comap
      (δ.prod ((atSplit σ (fun _ => 1)).comp (GU H.val).subtype)) ≤ integralSpecial H.val := by
  obtain ⟨n,deep⟩ := conjugate_deep H σ
  let J := (U.prod (fullLevel t I n)).comap
    (δ.prod ((atSplit σ (fun _ => 1)).comp (GU H.val).subtype))
  have entries (x : GU H.val) (hx : x ∈ J) (j l : Fin 3) :
      IsIntegral ℤ (x.val.2.val j l) := by
    obtain ⟨u,g⟩ := hx
    have one := h.multiplier_one (σ := σ) (q := n) x u g
    apply integral_of_bounds
    intro v
    by_cases hv : (t : 𝓞 E) ∈ v.asIdeal
    · obtain ⟨i,rfl|rfl⟩ := cov v hv
      · exact valuation_of_bound _ _ (split_integral (σ := σ) (q := n) (x := x.val) g i j l)
      exact valuation_of_bound _ _ (deep x one g i j l)
    exact h.entries x u v hv j l
  refine ⟨n,?_⟩
  intro x hx
  have mem : x.val ∈ Cosets.lattice δ (atSplit σ (fun _ => 1)) U n :=
    (Cosets.mem _ _ _ _ _).mpr ⟨x.property,hx⟩
  obtain ⟨one,det,_⟩ := (h.levels cov (fun _ => 1) n).special
    (Classical.arbitrary I) ha (GeneralLinearGroup.det H).ne_zero mem
  exact ⟨⟨one,Units.ext det⟩,entries x hx,entries x⁻¹ (J.inv_mem hx)⟩

end
end ACSP.Picard.Sim
