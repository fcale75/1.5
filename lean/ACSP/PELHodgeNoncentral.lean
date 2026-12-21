import ACSP.PELCartan

/-! # Conjugation by the Hodge homomorphism at i -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local instance : TopologicalSpace (T) := moduleTopology ℝ (T)
local instance : IsModuleTopology ℝ (T) := ⟨rfl⟩
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
open QuasiSplit
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)

variable (L : RealStructures a d)

omit [IsTotallyReal F] in
theorem cartan_conjugation (X : Module.End ℝ (T)) (x : T) :
    let A := (pelAction ℝ a d (hodgeHom d L imaginaryUnit)).2
    cartan d L X x = A (X (A.symm x)) := by
  let A := (pelAction ℝ a d (hodgeHom d L imaginaryUnit)).2
  have inverse : A.symm x = -L.val x := by
    apply A.injective
    rw [LinearEquiv.apply_symm_apply,map_neg,show A (L.val x) = L.val (L.val x) from
      hodge_at_i d L _, L.property.2.2.1,neg_neg]
  change cartan d L X x = A (X (A.symm x))
  rw [inverse,map_neg,map_neg,cartan_apply]
  exact congrArg Neg.neg (hodge_at_i d L _).symm

theorem two_polarized_points : Nontrivial Structures := by
  have mem : ![1,0,-2] ∈ domain := by
    refine ⟨rfl,?_⟩
    rw [chart _ rfl]
    norm_num
  have ne : (⟨center,center_mem⟩ : Line) ≠ ⟨_,mem⟩ := by
    intro h
    have eq := congrArg (fun v : Line => v.val 2) h
    norm_num [center] at eq
  exact ⟨_,_,polarizedBall.injective.ne ne⟩

include ha neg pos other in
theorem hodge_noncentral :
    ∃ g : groupOver ℝ a d, ¬ Commute (hodgeHom d L imaginaryUnit) g := by
  obtain ⟨φ,u,hp⟩ := positive_extension ha σ
  obtain ⟨R,hr⟩ := complex_basis (fun i => σ (d i).val) neg pos
  have eq : pullForm R (witt (1:ℂ)) = φ.mapMatrix (diagonalForm a d) :=
    hr.trans (form_at u d).symm
  obtain ⟨e,_⟩ := realizes_polarized ha d σ other φ u hp eq
  let f : Structures ≃ₜ RealStructures a d := e
  let _ := two_polarized_points
  obtain ⟨N,hn⟩ := exists_ne (f.symm L)
  let M := f N
  have ne : M ≠ L := fun h => hn (f.eq_symm_apply.mpr h)
  obtain ⟨g,_,hg⟩ := (real_isometry_orbit ha d σ neg pos other).2 L M
  refine ⟨g,fun comm => ne ?_⟩
  apply Subtype.ext
  funext x
  have h := hodge_equivariant d L M g hg imaginaryUnit
  rw [← comm.eq,mul_inv_cancel_right] at h
  rw [← hodge_at_i d L,← hodge_at_i d M,h]

end
end ACSP.Picard.Sim.PEL

