import ACSP.SphericalBorel
import ACSP.ContractAverages

/-! # Hecke eigenvectors, scalar action and invariant functionals at compact level -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil
noncomputable section
variable {P k A X : Type} [Field P] [Field k] [Group A] [AddCommGroup X] [Module k X]
    {U : Subgroup A} {O : Subring P} {σ : A →* X ≃ₗ[k] X} {i : GL (Fin 2) P →* A}

open Picard Frequency
variable (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    [IsAlgClosed k] [FiniteDimensional k (fixedSpace σ U)]
    (exists_fixed : ∃ x ∈ fixedSpace σ U, x ≠ 0)

include exists_fixed in
theorem fixed_eigen (D : Module.End k X) (st : ∀ x ∈ fixedSpace σ U, D x ∈ fixedSpace σ U) :
    ∃ (x : X) (a : k), x ∈ fixedSpace σ U ∧ x ≠ 0 ∧ D x = a • x := by
  obtain ⟨y,hy,ny⟩ := exists_fixed
  have : Nontrivial (fixedSpace σ U) :=
    ⟨⟨⟨y,hy⟩,0,fun h => ny (congrArg Subtype.val h)⟩⟩
  let d : Module.End k (fixedSpace σ U) := D.restrict st
  obtain ⟨a,ha⟩ := d.exists_eigenvalue
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  exact ⟨x.val,a,x.property,fun e => hx.2 (Subtype.ext e),congrArg Subtype.val hx.apply_eq_smul⟩

include irr exists_fixed in
theorem scalar_action {u : A} (central : ∀ g, Commute u g) :
    ∃ c : kˣ, ∀ y, σ u y = c.val • y := by
  let D : Module.End k X := (σ u).toLinearMap
  have comm (g : A) (y : X) : σ g (D y) = D (σ g y) := by
    change σ g (σ u y) = σ u (σ g y)
    rw [← LinearEquiv.mul_apply,← map_mul,← (central g).eq,map_mul,LinearEquiv.mul_apply]
  obtain ⟨x,c,_,nx,e⟩ := fixed_eigen exists_fixed D
    (fun x hx g hg => by rw [comm,hx g hg])
  have st : Stable σ (D.eigenspace c) := by
    intro g y hy
    rw [Module.End.mem_eigenspace_iff,← comm,Module.End.mem_eigenspace_iff.mp hy,map_smul]
  have top := irr _ st ((Submodule.ne_bot_iff _).mpr ⟨x,Module.End.mem_eigenspace_iff.mpr e,nx⟩)
  have nc : c ≠ 0 := by
    intro z
    rw [z,zero_smul] at e
    exact nx ((σ u).injective (e.trans (map_zero _).symm))
  exact ⟨Units.mk0 c nc,fun y => Module.End.mem_eigenspace_iff.mp (show y ∈ D.eigenspace c by rw [top]; trivial)⟩

variable [TopologicalSpace A] [IsTopologicalGroup A]

include exists_fixed in
theorem hecke_eigen (q : HeckePlace U) :
    ∃ (x : X) (a : k), x ∈ fixedSpace σ U ∧ x ≠ 0 ∧
      ∑ g ∈ q.S, σ g x = a • x := by
  let D : Module.End k X := ∑ g ∈ q.S, (σ g).toLinearMap
  have eq (x : X) : D x = ∑ g ∈ q.S, σ g x := LinearMap.sum_apply _ _ _
  obtain ⟨x,a,h,n,e⟩ := fixed_eigen exists_fixed D (fun x h => by rw [eq]; exact fixed_sum q h)
  exact ⟨x,a,h,n,(eq x).symm.trans e⟩

omit [FiniteDimensional k (fixedSpace σ U)] [IsAlgClosed k] in
theorem compact_functional [CharZero k] [TotallyDisconnectedSpace A]
    (cp : IsCompact (U : Set A)) (sm : Smooth σ)
    {x : X} (hx : x ∈ fixedSpace σ U) (nx : x ≠ 0) :
    ∃ l : X →ₗ[k] k, l x ≠ 0 ∧ ∀ g ∈ U, ∀ y, l (σ g y) = l y := by
  let _ := isCompact_iff_compactSpace.mp cp
  have orders (N : OpenNormalSubgroup U) : (Nat.card (U ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0 := by
    have : Finite (U ⧸ N.toOpenSubgroup.toSubgroup) :=
      N.toOpenSubgroup.toSubgroup.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have avg := compact_averages (σ.comp U.subtype) 1 orders
    (fun y => (sm y).comp_continuous continuous_subtype_val) (IsLocallyConstant.const _)
  have e : Eigen (σ.comp U.subtype) 1 x := by
    intro g
    rw [MonoidHom.one_apply,Units.val_one,one_smul]
    exact hx g.val g.property
  obtain ⟨l,n,h⟩ := (functional _ _ _).mp (occurs_of_eigen _ _ avg x nx e)
  refine ⟨l,n,fun g hg y => ?_⟩
  have eq := h ⟨g,hg⟩ y
  rw [MonoidHom.one_apply,Units.val_one,one_mul] at eq
  exact eq

end
end ACSP.ClassSet.Neighbor
