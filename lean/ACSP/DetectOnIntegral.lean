import ACSP.OneInversionPerfect
import ACSP.IntegralRowMinimum

/-! # A finitely generated test subgroup for rational characters

A subgroup containing a congruence level detects all rational abelian
characters when the rational commutators are dense. No equality between
the subgroup and the level is needed. -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel
open scoped commutatorElement
noncomputable section
variable {R H T : Type} [Group R] [Group H] [CommGroup T] [Finite T]

theorem finite_homs_of_fg [Group.FG H] : Finite (H →* T) := by
  obtain ⟨S,hs,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  have := fin.to_subtype
  apply Finite.of_injective (fun f : H →* T => fun s : S => f s.val)
  intro f g e
  have sub : Subgroup.closure S ≤ (f / g).ker := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact MonoidHom.mem_ker.mpr (div_eq_one.mpr (congrFun e ⟨x,hx⟩))
  ext x
  exact div_eq_one.mp (show f x / g x = 1 from MonoidHom.mem_ker.mp (sub (by rw [hs]; trivial)))

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : R →* G}

theorem finite_by_level [Group.FG H] (dense : DenseRange ρ) (perf : Dense (commutator G : Set G))
    (W : OpenSubgroup G) (j : H →* R) (le : lattice ρ W ≤ j.range) : Finite (R →* T) := by
  have : Finite (H →* T) := finite_homs_of_fg
  apply Finite.of_injective (fun f : R →* T => f.comp j)
  intro f g eq
  let χ := f / g
  have kill : commutator R ≤ χ.ker := by
    rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  ext x
  obtain ⟨_,hx,y,hy,rfl⟩ := mem_closure_iff.mp (dense_image_commutator dense perf (ρ x))
    {z | z⁻¹ * ρ x ∈ W} (W.isOpen.preimage (continuous_inv.mul continuous_const)) (by simp)
  obtain ⟨u,hu⟩ := le (show y⁻¹*x ∈ lattice ρ W by
    change ρ (y⁻¹*x) ∈ W
    rw [map_mul,map_inv]
    exact hx)
  have h : χ (y⁻¹*x) = 1 := by
    rw [← hu]
    exact div_eq_one.mpr (show f (j u) = g (j u) from DFunLike.congr_fun eq u)
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp (kill hy),inv_one,one_mul] at h
  exact div_eq_one.mp h

end
end ACSP.Arithmetic
