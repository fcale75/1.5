import ACSP.FiniteIsometryPerfect
import ACSP.OrbitAfterInversion

/-! # Local normal subgroups and injectivity of each coordinate -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Topology NumberField IsDedekindDomain OddDivision Sp
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
noncomputable section
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Nontrivial I] (B : QuaternionModel F D)
    (d : I → Fˣ) (norm : B.NormTheorem)
local notation "Pl" => HeightOneSpectrum (𝓞 F)


theorem normal_transfer {H J : Type} [Group H] [Group J] (f : H ≃* J)
    (normal : CentralOrFull J) : CentralOrFull H := by
  intro N n
  rcases normal (N.map f.toMonoidHom) (n.map f.toMonoidHom f.surjective) with z|all
  · refine Or.inl fun y hy => Subgroup.mem_center_iff.mpr fun g => f.injective ?_
    rw [map_mul,map_mul]
    exact Subgroup.mem_center_iff.mp (z ⟨y,hy,rfl⟩) _
  exact Or.inr (Subgroup.map_injective f.injective
    (all.trans (by rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr f.surjective])))

include norm in
theorem local_normal (v : Pl) : CentralOrFull ((groups B d).G v) := by
  let σ := algebraMap F (v.adicCompletion F)
  let a := localDiagonal d σ
  apply normal_transfer ((factors B d).model v)
  by_cases dv : B.divisionAt v
  · let R : CompletedDivision B (v.adicCompletion F) := ⟨σ,dv⟩
    apply Isotropic.normal R.model a
    obtain ⟨i,j,ne⟩ := exists_pair_ne I
    obtain ⟨x,y,h,_⟩ := hyperbolic d v norm ne
    refine ⟨x,h.1,?_⟩
    intro eq
    have one := h.2.2.1
    change x = 0 at eq
    simp [eq,QuaternionModel.hermitian] at one
  obtain ⟨δ,adj⟩ := SplitReduction.splitting dv
  apply normal_transfer ((B.localModel σ).standardRows a δ adj).equiv.symm
  exact fun N n => Sp.normal_subgroup N

omit [Nontrivial I] in
theorem local_injective (v : Pl) :
    Function.Injective (((groups B d).factor v).proj.comp (diagonal B d)) := by
  let σ := algebraMap F (v.adicCompletion F)
  change Function.Injective ((factors B d).loc v)
  exact ((factors B d).model v).symm.injective.comp
    (extendGroup_injective (B.toLocal σ) (B.local_form d σ) (B.toLocal σ).injective)

omit [Nontrivial I] in
theorem local_noncentral {t : (B.hermitian d).group}
    (h : t ∉ Subgroup.center (B.hermitian d).group) (v : Pl) :
    ((groups B d).factor v).proj (diagonal B d t) ∉ Subgroup.center ((groups B d).G v) := by
  intro cen
  apply h
  refine Subgroup.mem_center_iff.mpr fun g => local_injective B d v ?_
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp cen _

end
end ACSP.Arithmetic.FiniteIsometries
