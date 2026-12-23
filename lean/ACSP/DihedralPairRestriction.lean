import ACSP.DihedralLatticeEquiv

/-! # The two reflection subgroups from the auxiliary affine action

The bound from Theorem B is imposed only over the rationals.
Commutation can be checked on rational isometries before completion.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Principal Kernel Inversion Topology
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G T A Δ : Type} [Group R] [Group G] [Group T] [Group A] [Group Δ]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [IsTopologicalGroup A]
    {ρ : R →* G} {U : OpenSubgroup G} {σ : T →* A} {V : OpenSubgroup A} {η : G →* A}
    {ι : R →* T} {S J : Subgroup R}

omit [IsTopologicalGroup A] in
theorem commute_mapped {B : Type} [Group B] (e : Δ ≃* lattice σ V)
    (l : Δ →* B) (b : B →* T) (inj : Function.Injective b)
    (coords : ∀ z, b (l z) = (e z).val) {s : B}
    (comm : ∀ x ∈ S, Commute (ι x) (b s)) (z : lattice σ V) (hz : z.val ∈ S.map ι) :
    Commute (l (e.symm z)) s := by
  obtain ⟨x,hx,h⟩ := hz
  apply inj
  rw [map_mul,map_mul,coords,MulEquiv.apply_symm_apply,← h]
  exact (comm x hx).eq

variable {k Y M Z : Type} [Field k] [Group Y] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}
    {B : Action D Y} {s u : B.Δ} (P : Plane B s u)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra k₀ k] [Algebra.IsAlgebraic k₀ k]
    [Group.FG B.Δ] [T2Space A] [TotallyDisconnectedSpace A]
    (cv : IsCompact (V : Set A)) (e : Δ ≃* lattice σ V) (l : Δ →* B.Δ)

def Plane.LatticeSign : Prop :=
  ∀ κ : (latticeProjection cv e).ker →* ℤˣ, IsLocallyConstant κ → (∃ x, κ x = -1) →
    ∀ x : (latticeProjection cv e).ker,
      lin (P.completed k₀ (completedInclusion l x.val)) = ((κ x).val : k)

theorem Plane.auxiliary_sign (d : CircleGenerator (GroupOf σ V) (p σ V).ker)
    (sign : P.LatticeSign k₀ cv e l) (x : (p σ V).ker) :
    lin (P.completed k₀ (onKernel cv (l.comp e.symm.toMonoidHom) x)) = ((d.sign x).val : k) := by
  let a := auxiliaryKernel cv e
  let χ := d.sign.comp a.toMonoidHom
  have lc : IsLocallyConstant χ := d.lc.comp_continuous a.continuous
  obtain ⟨z,hz⟩ := d.nontrivial
  obtain ⟨y,rfl⟩ := a.surjective z
  rw [← auxiliary_apply]
  refine (sign χ lc ⟨y,hz⟩ (a.symm x)).trans ?_
  change ((d.sign (a (a.symm x))).val : k) = _
  rw [ContinuousMulEquiv.apply_symm_apply]

variable [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology A] [Group.IsPerfect T]

theorem Plane.restrict_auxiliary_pair (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (full : DenseRange σ) (ct : Continuous η) (eq : ∀ x, σ (ι x) = η (ρ x))
    (d : CircleGenerator (GroupOf ρ U) (p ρ U).ker) (size : Nat.card (MeasurableMeta σ) = 2)
    {S₀ : Subgroup R} (plane : PlaneIn ρ σ η S₀) (sign : P.LatticeSign k₀ cv e l)
    (b : B.Δ →* T) (inj : Function.Injective b) (coords : ∀ z, b (l z) = (e z).val)
    (first : ∀ x ∈ S, Commute (ι x) (b s)) (second : ∀ x ∈ J, Commute (ι x) (b (u*s))) :
    Nonempty (ReflectedAction d.sign (inside ρ U S) (inside ρ U J) k) := by
  obtain ⟨w,rat⟩ := ArithmeticLift.exists_over cp cv full ct eq
  let a := arithmeticGenerator cv full size
  have h := (w.restrict_sign d a cp dense cv full plane).1
  exact ⟨w.pullAction rat h (P.signed_restriction k₀ cv (l.comp e.symm.toMonoidHom)
    (P.auxiliary_sign k₀ cv e l a sign) (commute_mapped e l b inj coords first)
    (commute_mapped e l b inj coords second))⟩

end
end ACSP.Arithmetic.Dihedral
