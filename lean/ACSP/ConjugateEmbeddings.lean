import ACSP.PELAdjoint
import ACSP.SplitEvaluation

/-! # The two embeddings of the CM field over each embedding of its real subfield -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra
open scoped Matrix MatrixGroups
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "L" => GL (Fin 3) K
local notation "P" => ProjGenLinGroup (Fin 3) K

def below (τ : T) : I := τ.comp (IsScalarTower.toAlgHom ℚ F E)
def bar (τ : T) : T := τ.comp starRingAut.toRatAlgEquiv.toAlgHom

theorem bar_apply (τ : T) (x : E) : bar τ x = τ (star x) := rfl

theorem bar_bar (τ : T) : bar (bar τ) = τ := by
  apply AlgHom.ext
  intro x
  rw [bar_apply,bar_apply,star_star]

theorem bar_ne (τ : T) : bar τ ≠ τ := by
  intro h
  have e := AlgHom.congr_fun h (omega : E)
  rw [bar_apply,PEL.root_star] at e
  exact PEL.root_nonzero (neg_eq_self.mp (τ.injective e))

theorem below_bar (τ : T) : below (bar τ) = below τ := by
  apply AlgHom.ext
  intro x
  change τ (star (algebraMap F E x)) = τ (algebraMap F E x)
  have eq := algebraMap_trace_eq_add_star (algebraMap F E x)
  rw [trace_algebraMap,map_mul,map_ofNat,two_mul] at eq
  rw [add_left_cancel eq.symm]

theorem pair {τ υ : T} (h : below τ = below υ) : τ = υ ∨ τ = bar υ := by
  have eq : τ (omega : E) ^ 2 = υ (omega : E) ^ 2 := by
    rw [← map_pow,← map_pow,pow_two,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
    exact AlgHom.congr_fun h a
  have same (u : T) (hu : below τ = below u) (r : τ omega = u omega) : τ = u := by
    apply AlgHom.ext
    rintro ⟨x,y⟩
    have s (z : F) : τ (algebraMap F E z) = u (algebraMap F E z) := AlgHom.congr_fun hu z
    rw [mk_eq_add_smul_omega,Algebra.smul_def,map_add,map_mul,map_add,map_mul,r,s,s]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
  · exact .inl (same υ h e)
  exact .inr (same _ (by rw [below_bar,h]) (by rw [bar_apply,PEL.root_star,map_neg,e]))

def Section (s : (I) → (T)) : Prop := ∀ i, below (s i) = i

theorem exists_section [IsAlgClosed K] : ∃ s : (I) → (T), Section s := by
  have lift (i : I) : ∃ τ : T, below τ = i := by
    let _ : Algebra F K := i.toAlgebra
    let f : E →ₐ[F] K := IsAlgClosed.lift
    exact ⟨f.toRingHom.toRatAlgHom,AlgHom.ext fun x => f.commutes x⟩
  choose s hs using lift
  exact ⟨s,hs⟩

theorem transitive [Normal ℚ K] {D : Type} [Field D] [NumberField D] (τ υ : D →ₐ[ℚ] K) :
    ∃ γ : Gal(K/ℚ), γ.toAlgHom.comp τ = υ := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ D
  let b := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsSeparable.isIntegral ℚ x) hx
  obtain ⟨γ,hγ⟩ := minpoly.exists_algEquiv_of_root
    (show IsAlgebraic ℚ (υ b.gen) from (IsIntegral.of_finite ℚ b.gen).map υ |>.isAlgebraic)
    (show Polynomial.aeval (τ b.gen) (minpoly ℚ (υ b.gen)) = 0 by
      rw [minpoly.algHom_eq υ υ.injective,← minpoly.algHom_eq τ τ.injective,minpoly.aeval])
  exact ⟨γ,b.algHom_ext hγ⟩

end
end ACSP.Picard.Sim.Geometric
