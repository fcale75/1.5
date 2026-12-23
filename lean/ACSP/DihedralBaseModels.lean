import ACSP.DihedralOmission

/-! # Geometry at arbitrary levels and the quotient on every integral model -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Trace Module Kernel Topology
open NumberField IsDedekindDomain Inversion Inversion.ProjectivePair.Cech Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance 2000] MulOpposite.instAlgebra
noncomputable section
variable {r : ℕ} [Fact r.Prime] [Fact (2 < r)] {k : Type} [Field k] [CharP k r]
    [IsAlgClosed k] {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {R : QuaternionModel ℚ D} (hr : R.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), R.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal)
variable [NeZero (2 : k)] {inv : AbelianInvariants k} (inputs : RationalInputs r k inv)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
    [CharZero D] [CharZero Dᵐᵒᵖ] {F E V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing E] [StarRing E] [Algebra F E] [CharZero E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V]
    {B : QuaternionModel F E} {H : Form E V} (M : BaseChange R.opposite B)
    {σ : F →+* ℝ} {u : V} {a : F} {m : ℕ} (sig : Signature H σ u a)
    (hd : B.definite) (dim : 3 + m = finrank E V)
local notation "law" => PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
local notation "δ" => isometryDiagonal sig law dim
local notation "G" => FiniteIsometries.groups B (sig.diagonal m)
open FiniteIsometries
open IntegralRows Principal
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)

include M hr ram inputs k₀ in
set_option maxHeartbeats 3200000 in
theorem base_geometry (aux : OmittedSplit ℚ) (omitF : OmittedSplit F)
    (mp : TheoremB.allPlacesC F)
    (U : OpenSubgroup (G).H) (cp : IsCompact (U : Set (G).H)) :
    Geometry H σ r (δ) U := by
  obtain ⟨c,separate,meet,_,q,ct,sur,eq⟩ :=
    geometry_from_trace hr ram inputs k₀ M sig hd dim (aux.almost R.opposite hr)
      U cp mp (omitF.almost B hd m _)
  let i := kernelEquiv (δ) U cp
  refine ⟨c,⟨q.comp i.symm.toMonoidHom,ct.comp i.symm.continuous,
    sur.comp i.symm.surjective,?_⟩,separate,meet,?_⟩
  · intro x
    exact (eq (i.symm x)).trans (congrArg c.sign (i.apply_symm_apply x))
  intro size L J l j left right
  refine ⟨separate L J (line_space (by omega) left l) (line_space (by omega) right j),?_⟩
  intro test
  by_contra bad
  exact meet L J (intersection_space B hd sig size l j bad) test

include M hr ram inputs k₀ in
set_option maxHeartbeats 2300000 in
theorem base_models (aux : OmittedSplit ℚ) (omitF : OmittedSplit F)
    (mp : TheoremB.allPlacesC F) :
    Geometry H σ r (δ) (box).level ∧ Models H r (δ) (box).level := by
  have h := base_geometry hr ram inputs k₀ M sig hd dim aux omitF mp
    (box).level (box).level_compact
  exact ⟨h,models_of_geometry sig law dim h⟩

end
end ACSP.Arithmetic.Dihedral
