import ACSP.ClassNeighbors
import ACSP.SubgroupTest
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Hecke representatives supported at a single place

Project the left factor of u a v to the place of a. The discarded
factor commutes with a and belongs to the level, so this does not
change the coset modulo the level on the right. Compactness and
openness give a finite set of cosets.
-/
namespace ACSP.ClassSet
open Detection DoubleCoset
noncomputable section
variable {A T : Type} [Group A] [TopologicalSpace A] [Group T]
    {U Γ : Subgroup A} {e : T →* A} {ε : A → Bool}

structure HeckePlace (U : Subgroup A) where
  L : Type
  [group : Group L]
  v : Factor L A
  a : L
  level : ∀ u ∈ U, v.incl (v.proj u) ∈ U
  compact : IsCompact (U : Set A)
  op : IsOpen (U : Set A)

attribute [instance] HeckePlace.group
namespace HeckePlace
variable (q : HeckePlace U)

def element : A := q.v.incl q.a

def localRep (u : U) : A := q.v.incl (q.v.proj u) * q.element

def coset (u : U) : A ⧸ U := QuotientGroup.mk (u.val * q.element)

theorem localRep_mem (u : U) : q.localRep u ∈ doubleCoset q.element U U :=
  mem_doubleCoset.mpr ⟨_,q.level _ u.property,1,U.one_mem,(mul_one _).symm⟩

theorem localRep_coset (u : U) : QuotientGroup.mk (q.localRep u) = q.coset u := by
  let b := q.v.incl (q.v.proj u)
  let c := b⁻¹*u.val
  have hc : c ∈ U := U.mul_mem (U.inv_mem (q.level _ u.property)) u.property
  have he : q.v.proj c = 1 := by
    unfold c b
    rw [map_mul,map_inv,q.v.left,inv_mul_cancel]
  have apart : q.element*c = c*q.element := (q.v.apart q.a c he).eq
  have eq : q.localRep u * c = u.val * q.element := by
    change b * q.element * c = _
    rw [mul_assoc,apart,← mul_assoc,mul_inv_cancel_left]
  unfold coset
  rw [← eq,QuotientGroup.mk_mul_of_mem _ hc]

variable [IsTopologicalGroup A]

theorem finite : (Set.range q.coset).Finite := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp q.compact
  let _ : DiscreteTopology (A ⧸ U) := QuotientGroup.discreteTopology q.op
  have ct : Continuous q.coset :=
    QuotientGroup.continuous_mk.comp (continuous_subtype_val.mul continuous_const)
  exact (isCompact_range ct).finite_of_discrete

def rep (x : Set.range q.coset) : A := q.localRep x.property.choose

omit [IsTopologicalGroup A] in
theorem rep_coset (x : Set.range q.coset) : QuotientGroup.mk (q.rep x) = x.val :=
  (q.localRep_coset _).trans x.property.choose_spec

def S : Finset A :=
  let _ := q.finite.fintype
  (Set.finite_range q.rep).toFinset

theorem mem {d : A} : d ∈ q.S ↔ ∃ x, q.rep x = d := Set.Finite.mem_toFinset _

theorem support {d : A} (hd : d ∈ q.S) : ∃ u : U, d = q.localRep u := by
  obtain ⟨x,rfl⟩ := q.mem.mp hd
  exact ⟨_,rfl⟩

theorem inside (d : A) (hd : d ∈ q.S) : d ∈ doubleCoset q.element U U := by
  obtain ⟨u,rfl⟩ := q.support hd
  exact q.localRep_mem u

theorem unique (d : A) (hd : d ∈ doubleCoset q.element U U) :
    ∃! y, y ∈ q.S ∧ y⁻¹*d ∈ U := by
  obtain ⟨u,hu,b,hb,rfl⟩ := mem_doubleCoset.mp hd
  let x := Set.rangeFactorization q.coset (⟨u,hu⟩ : U)
  have eq : x.val = QuotientGroup.mk (u*q.element*b) :=
    (QuotientGroup.mk_mul_of_mem _ hb).symm
  refine ⟨q.rep x,⟨q.mem.mpr ⟨x,rfl⟩,QuotientGroup.eq.mp ((q.rep_coset x).trans eq)⟩,?_⟩
  rintro y ⟨hy,h⟩
  obtain ⟨z,rfl⟩ := q.mem.mp hy
  exact congrArg q.rep (Subtype.ext ((q.rep_coset z).symm.trans ((QuotientGroup.eq.mpr h).trans eq.symm)))

theorem representatives : Representatives U q.S :=
  Representatives.of_double_coset _ q.inside q.unique

theorem away {b d : A} (hb : q.v.proj b = 1) (hd : d ∈ q.S) : d*b = b*d := by
  obtain ⟨u,rfl⟩ := q.support hd
  exact ((q.v.apart _ b hb).mul_left (q.v.apart _ b hb)).eq

theorem sign (sgn : Sign e Γ ε) (unram : ∀ u ∈ U, ε (q.v.incl (q.v.proj u)) = false)
    {d : A} (hd : d ∈ q.S) : ε d = ε q.element := by
  obtain ⟨u,rfl⟩ := q.support hd
  rw [localRep,sgn.mul,unram _ u.property,Bool.false_xor]

end HeckePlace
end
end ACSP.ClassSet
