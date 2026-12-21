import ACSP.ClassSubrepresentation
import ACSP.ClassSubquotient

/-! # Testing a class function on the images of irreducible quotients

A linear condition need not be invariant. If it fails, kill the largest
invariant subspace satisfying it and take a simple quotient which still
sees the generator. Its equivariant section detects the failure.
-/
namespace ACSP.Picard
open Generation Weil Frequency
noncomputable section
variable {G V k : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (x : V)

theorem simple_killing (W : Submodule k V) (st : Stable ρ W) (nx : x ∉ W) :
    ∃ Q : SimpleQuotient ρ x, ∀ y : cyclic ρ x, y.val ∈ W → Q.N.mkQ y = 0 := by
  let M := cyclic ρ x
  let μ := Shear.restrict ρ M (orbit_stable ρ x)
  let z := generator ρ x
  let H := W.comap M.subtype
  have miss : z ∉ H := nx
  obtain ⟨N,T,sub,nz,act,ess⟩ := quotient_avoiding μ z H miss
    (fun g y h => st g y.val h)
  have one (v) : T 1 v = v := by
    obtain ⟨y,rfl⟩ := N.mkQ_surjective v
    rw [act,map_one]
    rfl
  have mul (g h v) : T (g*h) v = T g (T h v) := by
    obtain ⟨y,rfl⟩ := N.mkQ_surjective v
    rw [act,act,act,map_mul,LinearEquiv.mul_apply]
  let σ : G →* (M ⧸ N) ≃ₗ[k] (M ⧸ N) :=
    { toFun := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
        (by apply LinearMap.ext; intro v; exact (mul g g⁻¹ v).symm.trans (by rw [mul_inv_cancel,one,LinearMap.id_apply]))
        (by apply LinearMap.ext; intro v; exact (mul g⁻¹ g v).symm.trans (by rw [inv_mul_cancel,one,LinearMap.id_apply]))
      map_one' := LinearEquiv.ext one
      map_mul' := fun g h => LinearEquiv.ext (mul g h) }
  refine ⟨⟨N,σ,act,nz,?_⟩,fun y h => (Submodule.Quotient.mk_eq_zero N).mpr (sub h)⟩
  intro U stable ne
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have mem : N.mkQ z ∈ U := ess U stable v hv nv
  apply top_unique
  intro a _
  obtain ⟨y,rfl⟩ := N.mkQ_surjective a
  have le : M ≤ (U.comap N.mkQ).map M.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    refine ⟨μ g z,?_,rfl⟩
    change N.mkQ (μ g z) ∈ U
    rw [← act]
    exact stable g _ mem
  obtain ⟨b,hb,e⟩ := le y.property
  exact (show b = y from Subtype.ext e) ▸ (show N.mkQ b ∈ U from hb)

end
end ACSP.Picard

namespace ACSP.ClassSet
open Filter Topology Weil Picard Generation DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ U : Subgroup A} {f : Classes Γ U → K}
local notation "π₀" => regular A K
local notation "x₀" => pullClass Γ U K f
variable (D : ClassData Γ) (e : K ≃+* ℂ) (op : IsOpen (U : Set A))
    (Q : SimpleQuotient (regular A K) (pullClass Γ U K f))
local notation "V" => (cyclic (π₀) (x₀) ⧸ Q.N)

def componentMap : (V) →ₗ[K] (A → K) :=
  (cyclic (π₀) (x₀)).subtype.comp ((occurrence Q op).liftForm D e)

theorem component_action (g : A) (y : V) :
    componentMap D e op Q (Q.σ g y) = π₀ g (componentMap D e op Q y) :=
  congrArg Subtype.val ((occurrence Q op).liftForm_equivariant D e g y)

theorem component_injective : Function.Injective (componentMap D e op Q) := by
  intro a b h
  let M := occurrence Q op
  exact (M.liftForm_section D e a).symm.trans
    ((congrArg M.p (Subtype.ext h)).trans (M.liftForm_section D e b))

theorem component_smooth (y : V) : IsLocallyConstant (componentMap D e op Q y) := by
  let M := occurrence Q op
  have h := M.smooth _ (M.liftForm D e y).property
  have lc : IsLocallyConstant (fun g : A => componentMap D e op Q y (1*g)) :=
    h.comp (fun z => z 1)
  simpa only [one_mul] using lc

theorem all_components (S : Submodule K (A → K))
    (test : ∀ Q : SimpleQuotient (π₀) (x₀), ∀ y, componentMap D e op Q y ∈ S) :
    x₀ ∈ S := by
  let W : Submodule K (A → K) := ⨅ g, S.comap (π₀ g).toLinearMap
  have mem (z : A → K) : z ∈ W ↔ ∀ g, π₀ g z ∈ S :=
    Submodule.mem_iInf (fun g => S.comap (π₀ g).toLinearMap)
  have stable : Stable (π₀) W := by
    intro g y hy
    apply (mem _).mpr
    intro a
    rw [← LinearEquiv.mul_apply,← map_mul]
    exact (mem _).mp hy _
  by_contra bad
  have no : x₀ ∉ W := by
    intro h
    exact bad (by simpa using (mem _).mp h 1)
  obtain ⟨q,kill⟩ := simple_killing (π₀) (x₀) W stable no
  let M := occurrence q op
  let y := imageVector q
  apply q.nz
  change y = 0
  rw [← M.liftForm_section D e y]
  apply kill
  apply (mem _).mpr
  intro g
  exact (component_action D e op q g y) ▸ test q (q.σ g y)

end
end ACSP.ClassSet
