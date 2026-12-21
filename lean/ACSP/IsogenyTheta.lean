import ACSP.TorusRepresentatives
import ACSP.HyperplaneTheta

/-! # The determinant criterion from the action on torsion

The geometric input specifies the action on torsion and the pullback
vector. The representatives and the permutation of a basis are derived.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels RankOne Sp Theta
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I M : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup M] [Module (ZMod p) M]
    {b : M →ₗ[ZMod p] Vec I (ZMod p)} {i : I}
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {S A : Type} [Group S] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {P Q : OpenSubgroup A} {δ : S →* A}

structure IsogenyAction (δ : S →* A) (χ : lattice δ P →* kˣ)
    (D : CommonTorus p P Q) (b : M →ₗ[ZMod p] Vec I (ZMod p)) (i : I)
    (V : Type) [AddCommGroup V] [Module k V] where
  W : M → V ≃ₗ[k] V
  a : M → M → kˣ
  law : Law a W
  ω : V
  nz : ω ≠ 0
  fixed : Fixed (b.ker : Set M) W ω
  separates : Separates a (b.ker : Set M)
  dimension : Module.finrank k V = Nat.card b.range
  ρ : lattice δ Q →* V ≃ₗ[k] V
  torsion : Q.toSubgroup → M → M
  lc : ∀ m, IsLocallyConstant (fun g => torsion g m)
  α : (ZMod p)ˣ →* M ≃ₗ[ZMod p] M
  torus_action : ∀ u m, torsion (D.second (torus u)) m = α (reduceUnit u) m
  compatible : ∀ u m, b (α u m) = scalePair i u (b m)
  conjugate : ∀ (x : lattice δ Q) m v,
    ρ x (W m v) = W (torsion (atLevel δ Q.toSubgroup x) m) (ρ x v)
  pull : ∀ (x : lattice δ Q) (hx : x.val ∈ lattice δ P),
    ρ x ω = (χ ⟨x.val,hx⟩).val • ω

variable {χ : lattice δ P →* kˣ} {D : CommonTorus p P Q}

omit [IsTopologicalGroup A] in
theorem IsogenyAction.criterion (d : IsogenyAction δ χ D b i V)
    (h : Aligned b i) (odd : Odd p) :
    ∃ q : Translates p k V M (restSpace b i), Nonempty (Pullback δ χ D q) := by
  obtain ⟨rep,lift,perm⟩ := h.representatives d.α d.compatible
  have inj : Function.Injective (fun z => weight d.a (b.ker : Set M) (rep z)) := by
    intro x y e
    have eq : b (rep x - rep y) = 0 := d.separates _ _ e
    rw [map_sub,lift,lift,sub_eq_zero] at eq
    exact part_inj b i eq
  let q : Translates p k V M (restSpace b i) :=
    ⟨d.W,d.a,d.law,b.ker,d.ω,d.nz,d.fixed,rep,inj,d.dimension.trans h.size,odd_rest b i odd⟩
  refine ⟨q,⟨⟨d.ρ,d.torsion,d.lc,?_,d.conjugate,d.pull⟩⟩⟩
  intro u z
  exact (d.torus_action u _).trans (perm _ z)

open Inversion
variable {R Y Z Γ G : Type} [Group R] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] {E : Evaluation k Y Z}
    {F : Action E R} {s u : F.Δ} [Group Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {f : Γ →* G} {U : OpenSubgroup G}

theorem Plane.theta_of_isogeny (π : Plane F s u) (j : lattice f U →* F.Δ)
    (H : Subgroup Γ) {Q' : OpenSubgroup (adelic f H)}
    {D' : CommonTorus p (sublevel f H U) Q'} (large : 3 < p)
    (h : Aligned b i)
    (d : IsogenyAction (Arithmetic.diagonal f H)
      (π.lineCharacter.comp (onSubgroup j H)) D' b i V) : π.ThetaTest j H := by
  obtain ⟨q,w⟩ := d.criterion h ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  exact ⟨p,inferInstance,large,Q',D',V,M,restSpace b i,_,_,_,_,⟨0⟩,q,w⟩

end
end ACSP.Arithmetic.Dihedral
