import ACSP.ThetaLevel
import ACSP.ThetaTransport
import ACSP.ThetaLattice
import ACSP.DenseNormal

/-!
# Rational equivariance from the action on translations

Keep the integral operators at the other odd places fixed. On this
subspace the vectors fixed also by the integral operators here come
from the initial coherent cohomology. The action of the smaller
arithmetic level on these vectors is the only triviality required.
-/
namespace ACSP.Theta
open Inversion Sp Sp.Parameter
attribute [local instance] Arithmetic.OddProduct.symplectic_topology
noncomputable section
variable {k R G N Z I P : Type} [Field k] [Group R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [Fintype I] [DecidableEq I] [NontriviallyNormedField P] [CharZero P]
    {D : Evaluation k N Z} {A : Inversion.Action D R} {ρ : R →* G} {U : OpenSubgroup G}
    {π : G →* GroupSp I P} {ι : GroupSp I P →* G} {r : A.Δ}
    {B : Level ρ U π ι r.val} {ψ : Multiplicative P →* kˣ} {O : Subring P}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}
    {u : Vec I P → Z ≃ₗ[k] Z} {φ : Test k I P} {T : Test k I P →ₗ[k] Z}

structure Lifts (A : Inversion.Action D R) (r : A.Δ) (B : Level ρ U π ι r.val)
    (O : Subring P) (u : Vec I P → Z ≃ₗ[k] Z) where
  le : B.group ≤ A.Δ
  cov : ∀ (a : A.Δ) m z, A.classes a (u m z) = u (act (π (ρ a.val)) m) (A.classes a z)
  E : Submodule k Z
  translate : ∀ m z, z ∈ E → u m z ∈ E
  stable : ∀ a : A.Δ, a.val ∈ B.group → ∀ z, z ∈ E → A.classes a z ∈ E
  initial : ∀ a : A.Δ, ρ a.val ∈ B.small → ∀ z, z ∈ E →
    Fixed (lattice O) u z → A.classes a z = z

namespace Lifts
variable (L : Lifts A r B O u)

def action := A.classes.comp (Subgroup.inclusion L.le)

def localWeil (ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P) :=
  ω.comp ((π.comp ρ).comp A.Δ.subtype)

include L in
omit [IsTopologicalGroup G] [CharZero P] in
theorem compatible (cov : Covariant lc ω) :
    Transport (op lc) u (localWeil (A := A) (π := π) (ρ := ρ) ω) A.classes := by
  intro d m
  refine ⟨act (π (ρ d.val)) m,fun f => ?_,L.cov d m⟩
  exact congrArg (fun a : Test k I P ≃ₗ[k] Test k I P => a f) (cov (π (ρ d.val)) m 0)

theorem on_group (dense : DenseRange ρ) (i : I) (cov : Covariant lc ω)
    (cy : Cyclic (op lc) φ) (fixed : Fixed (lattice O) (op lc) φ)
    (sph : ∀ g ∈ U, ω (π g) φ = φ)
    (int : Intertwines (op lc) u T) (mem : T φ ∈ L.E) (d : B.group) (f : Test k I P) :
    L.action d (T f) = T (ω (B.localMap d) f) := by
  let σ := ω.comp B.localMap
  have tr : Transport (op lc) u σ L.action :=
    fun g => L.compatible cov (Subgroup.inclusion L.le g)
  let J := kernel (op lc) u σ L.action L.E
  have : J.Normal := normal tr (fun a => L.stable (Subgroup.inclusion L.le a) a.property)
  have top : J = ⊤ := by
    apply dense_symplectic i (B.dense dense) (B.small.isOpen.preimage B.ct)
      (show ι 1 ∈ B.small by rw [map_one]; exact B.small.one_mem)
    intro a ha F hF hE
    have sm := B.at_small a ha
    apply eq_of_ball tr cy hF a (sph _ (B.le sm))
    apply L.initial (Subgroup.inclusion L.le a) sm _ (hE φ)
    intro m hm
    rw [← hF,fixed _ hm]
  have hd : d ∈ J := by rw [top]; trivial
  exact equivariant d (hd _ int (values cy int mem L.translate)) f

def factor (dense : DenseRange ρ) (i : I) (cov : Covariant lc ω)
    (cy : Cyclic (op lc) φ) (fixed : Fixed (lattice O) (op lc) φ)
    (sph : ∀ g ∈ U, ω (π g) φ = φ) (smooth : ∀ y, IsLocallyConstant (fun h => ω h y))
    (int : Intertwines (op lc) u T) (mem : T φ ∈ L.E) (ref : A.classes r (T φ) = T φ) :
    A.Factor ρ U ι ω T where
  π := π
  cont := B.cont
  right := B.right
  commute := B.commute
  smooth := smooth
  rational := by
    have dg := L.on_group dense i cov cy fixed sph int mem
    have rg := equivariant r
      (eq_of_ball (L.compatible cov) cy int r (sph _ B.reflection) ref)
    intro a ha
    rcases B.split a ha with g|g
    · exact ⟨L.le g,dg ⟨a,g⟩⟩
    let b : B.group := ⟨r.val⁻¹ * a,g⟩
    have e : a = r.val * b.val := (mul_inv_cancel_left _ _).symm
    rw [e]
    refine ⟨A.Δ.mul_mem r.property (L.le b.property),fun f => ?_⟩
    change A.classes (r * Subgroup.inclusion L.le b) (T f) = _
    rw [map_mul,LinearEquiv.mul_apply,show A.classes (Subgroup.inclusion L.le b) (T f) =
      T (ω (B.localMap b) f) from dg b f,rg,map_mul,map_mul,map_mul,LinearEquiv.mul_apply]
    rfl

end Lifts
end
end ACSP.Theta
