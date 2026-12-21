import ACSP.HamiltonSmallerLevels
import ACSP.IntegralOpenLevels

/-! # A common congruence subgroup in the given integral model

Choose the initial subgroup inside any prescribed principal level.
The lower bound by a second principal level proves it is congruence.
Both choices precede the choice of the odd place. -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d


open Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    {S : Choices B d} {i : I}
local notation "δ" => FiniteIsometries.diagonal B d



open Principal IntegralRows
open scoped Classical
variable {Δ J : Type} [Group Δ] [Fintype J] [DecidableEq J]
    {j : Δ →* R} {A : Δ →* Module.End ℤ (J → ℤ)}

set_option maxHeartbeats 1800000 in
theorem Conclusion.congruence_subgroup (α : R ≃* (B.hermitian d).group)
    (h : Conclusion S i ((δ).comp α.toMonoidHom) k)
    (Y : IntegralModel j A)
    (toY : polynomialIn ((standardModel B I d).transport α) Y)
    (fromY : polynomialIn Y ((standardModel B I d).transport α)) (n : ℕ+) :
    ∃ W : OpenSubgroup (L).H,
      AllPlacesAt S i ((δ).comp α.toMonoidHom) k W ∧
      lattice ((δ).comp α.toMonoidHom) W ≤ (Principal.subgroup A n).toSubgroup.map j ∧
      ∃ r : ℕ+, (Principal.subgroup A r).toSubgroup.map j ≤
        lattice ((δ).comp α.toMonoidHom) W := by
  let X := (standardModel B I d).transport α
  obtain ⟨m,hm⟩ := X.refines_of_polynomial Y toY n
  obtain ⟨V,hV⟩ := principal_contains_open B I d m
  let W := V ⊓ S.level i
  refine ⟨W,h.smaller W inf_le_right,?_,?_⟩
  · intro g hg
    have hv : α g ∈ lattice δ V := (show δ (α g) ∈ W from hg).1
    obtain ⟨x,hx,ex⟩ := hV hv
    obtain ⟨y,hy,ey⟩ := hm x hx
    refine ⟨y,hy,ey.symm.trans ?_⟩
    exact (congrArg α.symm ex).trans (α.symm_apply_apply g)
  obtain ⟨t,ht⟩ := open_contains_principal B I d W
  obtain ⟨r,hr⟩ := Y.refines_of_polynomial X fromY t
  refine ⟨r,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,ex⟩ := hr y hy
  change j y = α.symm x.val at ex
  change δ (α (j y)) ∈ W
  rw [ex,α.apply_symm_apply]
  exact ht x hx

end HamiltonSplit
end
end ACSP.Arithmetic
