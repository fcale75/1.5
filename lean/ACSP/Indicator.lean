import ACSP.Frequency
import Mathlib.GroupTheory.Coset.Card

/-!
# An indicator matrix coefficient detects a coinvariant

Suppose a matrix coefficient of x for the twisted action is zero off
a subgroup and a nonzero constant on it. In any finite relation for x,
average over a subgroup containing all its translations. The average
of the relation is zero, whereas applying the functional gives the
nonzero constant times the size of a subgroup of a finite quotient.
-/
namespace ACSP.Frequency

variable {k V G Q : Type*} [Field k] [AddCommGroup V] [Module k V] [Group G] [Group Q]

theorem subgroup_order_unit [Fintype Q] (unit : (Fintype.card Q : k) ≠ 0)
    (K : Subgroup Q) [Fintype K] : (Fintype.card K : k) ≠ 0 := by
  obtain ⟨m,e⟩ := K.card_subgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at e
  intro z
  apply unit
  rw [e,Nat.cast_mul,z,zero_mul]

theorem sum_indicator [Fintype Q] (unit : (Fintype.card Q : k) ≠ 0)
    (K : Subgroup Q) (f : Q → k) {c : k} (nc : c ≠ 0)
    (onK : ∀ q ∈ K, f q = c) (offK : ∀ q ∉ K, f q = 0) :
    ∑ q, f q ≠ 0 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun q => q ∈ K) f,
    Finset.sum_eq_zero (f := fun q : {q // q ∉ K} => f q) (fun q _ => offK _ q.property),add_zero]
  have eq : (fun q : {q // q ∈ K} => f q) = fun _ => c := funext (fun q => onK _ q.property)
  rw [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_ne_zero (subgroup_order_unit unit K) nc

variable (ρ : G →* V ≃ₗ[k] V) (χ : G →* kˣ)

/-- Only simultaneous finite orbits on the finitely many vectors
in a putative relation are needed. -/
def LocalAverages : Prop :=
  ∀ S : Set G, S.Finite → ∀ T : Set V, T.Finite →
    ∃ H : Subgroup G, S ⊆ H ∧
      ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (p : H →* Q),
        Function.Surjective p ∧ (Fintype.card Q : k) ≠ 0 ∧
        ∀ a b, p a = p b → ∀ v ∈ T, twist ρ χ a.val v = twist ρ χ b.val v

def operator (a : G) : V →ₗ[k] V := ((χ a)⁻¹ : kˣ).val • (ρ a).toLinearMap

theorem annihilate [Fintype Q] {H : Subgroup G} (p : H →* Q) (s : Q → H)
    (section' : ∀ q, p (s q) = q) (g : H) (v : V)
    (orbit : ∀ a b, p a = p b → twist ρ χ a.val v = twist ρ χ b.val v) :
    (∑ q, operator ρ χ (s q).val) (ρ g.val v - (χ g.val : k) • v) = 0 := by
  let f := fun q => twist ρ χ (s q).val v
  have same (q) : twist ρ χ (s q).val (twist ρ χ g.val v) = f (q * p g) := by
    rw [← twist_mul]
    exact orbit (s q * g) (s _) (by rw [map_mul,section',section'])
  have perm : ∑ q, f (q * p g) = ∑ q, f q :=
    Fintype.sum_equiv (Equiv.mulRight (p g)) _ _ (fun _ => rfl)
  have eq : ρ g.val v = (χ g.val : k) • twist ρ χ g.val v := by
    rw [twist,← mul_smul,Units.mul_inv,one_smul]
  rw [eq,map_sub,map_smul,map_smul,LinearMap.sum_apply,LinearMap.sum_apply]
  change (χ g.val : k) • (∑ q, twist ρ χ (s q).val (twist ρ χ g.val v)) -
    (χ g.val : k) • (∑ q, f q) = 0
  simp_rw [same]
  rw [perm,sub_self]

theorem average_relation (avg : LocalAverages ρ χ) (x : V) (hx : x ∈ relations ρ χ) :
    ∃ (H : Subgroup G) (Q : Type) (_ : Group Q) (_ : Fintype Q) (p : H →* Q) (s : Q → H),
      (∀ q, p (s q) = q) ∧ (Fintype.card Q : k) ≠ 0 ∧
      (∀ a b, p a = p b → twist ρ χ a.val x = twist ρ χ b.val x) ∧
      (∑ q, operator ρ χ (s q).val) x = 0 := by
  obtain ⟨F,sub,mem⟩ := Submodule.mem_span_finite_of_mem_span hx
  choose z hz using fun y : F => sub y.property
  obtain ⟨H,contains,Q,_,_,p,onto,unit,act⟩ := avg
    (Set.range (fun y => (z y).1)) (Set.finite_range _)
    (insert x (Set.range (fun y => (z y).2))) ((Set.finite_range _).insert _)
  choose s hs using onto
  refine ⟨H,Q,_,_,p,s,hs,unit,fun a b h => act a b h _ (Set.mem_insert _ _),?_⟩
  let A := ∑ q, operator ρ χ (s q).val
  have le : Submodule.span k (F : Set V) ≤ A.ker := by
    apply Submodule.span_le.mpr
    intro y hy
    let i : F := ⟨y,hy⟩
    have e : ρ (z i).1 (z i).2 - (χ (z i).1 : k) • (z i).2 = y := hz i
    rw [SetLike.mem_coe,LinearMap.mem_ker,← e]
    exact annihilate ρ χ p s hs ⟨_,contains ⟨i,rfl⟩⟩ (z i).2
      (fun a b h => act a b h _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩))
  exact le mem

theorem indicator_detects (avg : LocalAverages ρ χ) (x : V) (K : Subgroup G)
    (l : V →ₗ[k] k) (nz : l x ≠ 0)
    (inside : ∀ g ∈ K, l (twist ρ χ g x) = l x)
    (outside : ∀ g ∉ K, l (twist ρ χ g x) = 0) :
    Occurs ρ χ x := by
  intro z
  obtain ⟨H,Q,_,_,p,s,hs,unit,act,e⟩ := average_relation ρ χ avg x
    ((Submodule.Quotient.mk_eq_zero _).mp z)
  let f := fun q => l (twist ρ χ (s q).val x)
  have zero : ∑ q, f q = 0 := by
    rw [LinearMap.sum_apply] at e
    have val := congrArg l e
    rw [map_sum,map_zero] at val
    exact val
  apply sum_indicator unit ((K.comap H.subtype).map p) f nz _ _ zero
  · rintro _ ⟨a,ha,rfl⟩
    unfold f
    rw [act _ _ (hs (p a))]
    exact inside _ ha
  · intro q h
    exact outside _ (fun mem => h ⟨s q,mem,hs q⟩)

theorem occurs_of_eigen (avg : LocalAverages ρ χ) (x : V) (nx : x ≠ 0)
    (eig : Eigen ρ χ x) : Occurs ρ χ x := by
  obtain ⟨l,nz⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k x).mp nx)
  exact indicator_detects ρ χ avg x ⊤ l nz (fun g _ => congrArg l ((fixed_iff _ _ _).mpr eig g))
    (fun _ h => False.elim (h trivial))

end ACSP.Frequency
