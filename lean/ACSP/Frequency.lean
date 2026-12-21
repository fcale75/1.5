import ACSP.OddDivision
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Algebra.BigOperators.Module
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Twisted coinvariants and a single compact projection

For Proposition 4.6 first choose a frequency on the entire local
unipotent group. A detecting linear functional then guarantees that
projection at any chosen compact level is nonzero. No simultaneous
subdivision of several frequency neighborhoods is needed.
-/
namespace ACSP.Frequency

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (χ : G →* kˣ)

def Eigen (x : V) : Prop := ∀ g, ρ g x = (χ g : k) • x

def relations : Submodule k V :=
  Submodule.span k (Set.range (fun a : G × V => ρ a.1 a.2 - (χ a.1 : k) • a.2))

def Occurs (x : V) : Prop := (relations ρ χ).mkQ x ≠ 0

theorem functional (x : V) : Occurs ρ χ x ↔
    ∃ f : V →ₗ[k] k, f x ≠ 0 ∧ ∀ g y, f (ρ g y) = (χ g : k) * f y := by
  constructor
  · intro h
    have ne := mt (Module.forall_dual_apply_eq_zero_iff k ((relations ρ χ).mkQ x)).mp h
    obtain ⟨l,hl⟩ := not_forall.mp ne
    let f := l.comp (relations ρ χ).mkQ
    refine ⟨f,hl,fun g y => ?_⟩
    have mem : ρ g y - (χ g : k) • y ∈ relations ρ χ :=
      Submodule.subset_span ⟨(g,y),rfl⟩
    have z : f (ρ g y - (χ g : k) • y) = 0 := by
      rw [LinearMap.comp_apply,(show (relations ρ χ).mkQ _ = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr mem),map_zero]
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at z
  · rintro ⟨f,nz,eq⟩ h
    have le : relations ρ χ ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨g,y⟩,rfl⟩
      change f (ρ g y - (χ g : k) • y) = 0
      rw [map_sub,map_smul,smul_eq_mul,eq,sub_self]
    exact nz (le ((Submodule.Quotient.mk_eq_zero _).mp h))

def twist (g : G) (x : V) := ((χ g)⁻¹ : kˣ).val • ρ g x

theorem twist_one (x : V) : twist ρ χ 1 x = x := by simp [twist]

theorem twist_mul (a b : G) (x : V) :
    twist ρ χ (a*b) x = twist ρ χ a (twist ρ χ b x) := by
  simp only [twist,map_mul,LinearEquiv.mul_apply,mul_inv_rev,Units.val_mul,
    map_smul,mul_smul]
  exact smul_comm _ _ _

theorem fixed_iff (x : V) : (∀ g, twist ρ χ g x = x) ↔ Eigen ρ χ x := by
  constructor
  · intro h g
    have e := congrArg (fun z : V => (χ g : k) • z) (h g)
    simpa only [twist,← mul_smul,Units.mul_inv,one_smul] using e
  · intro h g
    unfold twist
    rw [h g,← mul_smul,Units.inv_mul,one_smul]

/-- On the vector being projected it is enough that the twisted orbit
factors through one finite quotient of invertible order. -/
def FiniteOrbit (x : V) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (p : G →* Q),
    Function.Surjective p ∧ (Fintype.card Q : k) ≠ 0 ∧
      ∀ a b, p a = p b → twist ρ χ a x = twist ρ χ b x

/-- Average a single orbit, retaining all linear conditions which hold
on that orbit. This also handles lifting an eigenvector in a quotient. -/
theorem average {x : V} (finite : FiniteOrbit ρ χ x) :
    ∃ y : V, Eigen ρ χ y ∧
      ∀ W : Submodule k V, (∀ g, twist ρ χ g x - x ∈ W) → y - x ∈ W := by
  classical
  obtain ⟨Q,_,_,p,onto,unit,orbit⟩ := finite
  choose s hs using onto
  let v := fun a => twist ρ χ (s a) x
  let n := (Fintype.card Q : k)
  let y := n⁻¹ • ∑ a : Q, v a
  refine ⟨y,(fixed_iff ρ χ y).mp ?_,?_⟩
  · intro g
    have perm (a : Q) : twist ρ χ g (v a) = v (p g * a) := by
      unfold v
      rw [← twist_mul]
      exact orbit _ _ (by rw [map_mul,hs,hs])
    have e : ∑ a : Q, twist ρ χ g (v a) = ∑ a : Q, v a :=
      Fintype.sum_equiv (Equiv.mulLeft (p g)) _ _ perm
    unfold twist at e
    unfold twist y
    rw [map_smul,map_sum,smul_comm,Finset.smul_sum,e]
  · intro W hW
    have h := W.sum_mem (t := Finset.univ) (fun a _ => hW (s a))
    have sum : (∑ a : Q, v a) - n • x ∈ W := by
      simpa only [v,n,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
        Nat.cast_smul_eq_nsmul] using h
    have result := W.smul_mem n⁻¹ sum
    rwa [smul_sub,inv_smul_smul₀ unit] at result

/-- Smoothness supplies the finite quotient. For a pro-r group the
order hypothesis follows from having coefficient characteristic ≠ r. -/
theorem finite_of_smooth {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    {ρ : G →* V ≃ₗ[k] V} {χ : G →* kˣ} {x : V}
    (smooth : IsLocallyConstant (fun g => ρ g x)) (cont : IsLocallyConstant χ)
    (orders : ∀ N : OpenNormalSubgroup G, (Nat.card (G ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0) :
    FiniteOrbit ρ χ x := by
  have op := (smooth.isOpen_fiber x).inter (cont.isOpen_fiber 1)
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op (by simp)
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : Finite (G ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  let _ := Fintype.ofFinite (G ⧸ M)
  let p := QuotientGroup.mk' M
  refine ⟨G ⧸ M,inferInstance,inferInstance,p,QuotientGroup.mk'_surjective M,?_,?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact orders N
  · intro a b eq
    have mem : b⁻¹*a ∈ M := by
      apply (QuotientGroup.eq_one_iff _).mp
      change p (b⁻¹*a) = 1
      rw [map_mul,map_inv,eq,inv_mul_cancel]
    have fix : ρ (b⁻¹*a) x = x := (sub mem).1
    have one : χ (b⁻¹*a) = 1 := (sub mem).2
    have same : twist ρ χ (b⁻¹*a) x = x := by rw [twist,fix,one]; simp
    calc
      _ = twist ρ χ (b*(b⁻¹*a)) x := by rw [mul_inv_cancel_left]
      _ = _ := by rw [twist_mul,same]

theorem lift_eigen {x : V} (finite : FiniteOrbit ρ χ x)
    {T : Type*} [AddCommGroup T] [Module k T] (p : V →ₗ[k] T)
    (eq : ∀ g, p (ρ g x) = (χ g : k) • p x) :
    ∃ y : V, Eigen ρ χ y ∧ p y = p x := by
  obtain ⟨y,h,mod⟩ := average ρ χ finite
  refine ⟨y,h,?_⟩
  have m : y - x ∈ p.ker := by
    apply mod
    intro g
    rw [LinearMap.mem_ker,map_sub,twist,map_smul,eq,← mul_smul,Units.inv_mul,one_smul,sub_self]
  rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at m

/-- Project to any subgroup admitting a finite twisted orbit. The vector
can be chosen in the orbit span, preserving earlier local conditions. -/
theorem project {H : Type*} [Group H] (i : H →* G) {x : V} (freq : Occurs ρ χ x)
    (finite : FiniteOrbit (ρ.comp i) (χ.comp i) x) :
    ∃ y : V, y ≠ 0 ∧ Eigen (ρ.comp i) (χ.comp i) y ∧
      y ∈ Submodule.span k (Set.range (fun h => ρ (i h) x)) := by
  obtain ⟨f,hf,eq⟩ := (functional ρ χ x).mp freq
  obtain ⟨y,e,mod⟩ := average _ _ finite
  have ky : y - x ∈ f.ker := by
    apply mod
    intro h
    rw [LinearMap.mem_ker,map_sub,twist,map_smul,MonoidHom.comp_apply,
      MonoidHom.comp_apply,eq,smul_eq_mul,← mul_assoc,Units.inv_mul,one_mul,sub_self]
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at ky
  refine ⟨y,fun zero => hf (ky.symm.trans (by rw [zero,map_zero])),e,?_⟩
  let W := Submodule.span k (Set.range (fun h => ρ (i h) x))
  have hx : x ∈ W := Submodule.subset_span ⟨1,by simp⟩
  have sub := mod W (fun h => W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨h,rfl⟩)) hx)
  exact (W.sub_mem_iff_left hx).mp sub

end ACSP.Frequency
