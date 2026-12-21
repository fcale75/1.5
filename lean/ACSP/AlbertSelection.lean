import ACSP.AlbertLift
import ACSP.SubgroupTest

/-!
# Choosing the quaternionic subgroup and lifting the commutator

Only the ramified place enters the open set. At any other place
the matrix of the first reflection is determined by the rational point.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian Detection Topology
open scoped Matrix commutatorElement
noncomputable section

variable {F V : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {K D O : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Ring D] [StarRing D] [Algebra K D] [TopologicalSpace D] [IsTopologicalRing D]
    [ContinuousSMul K D] [ContinuousStar D] [T2Space D] [FiniteDimensional K D]
    [NoZeroDivisors D] [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O]
    (B : QuaternionModel K D) (C : Coordinates K D O) {b : Kˣ} {N : Composition K O}
    [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul K O]
    {T : ScalarStar K O} {σ : F →+* K} (e : Composition.Extension M N σ)
    {A : Type} [Group A] [TopologicalSpace A]
local notation "Γ" => automorphisms (weights d) S
local notation "G" => automorphisms (weights b) T
local notation "J" => space (weights b) T
local notation "I" => Composition.Subplane M σ

include B C e in
theorem choose_lift [TopologicalSpace G]
    (top : IsInducing (fun g : G => fun y : J => (g.val y).val))
    (cr : Continuous N.re) (cn : Continuous N.norm)
    (r : Factor G A) (ci : Continuous r.incl) (cp : Continuous r.proj)
    (ρ : Γ →* A)
    (extend : ∀ g i j, (moved (r.proj (ρ g))).val i j = e.ι ((moved g).val i j))
    (W : ∀ P : I, Coordinates F P.algebra V) (agree : ∀ P, (W P).incl = P.toPair.map)
    {s : Γ} (hs : IsAxis s) :
    ∃ Z : Set A, IsOpen Z ∧ (1 : A) ∈ closure Z ∧ ∀ g, ρ g ∈ Z →
      ∃ P : I, ∃ a : isometries (gram (D := P.algebra) (d : F)),
        (W P).subgroup P.toPair.model d S a = ⁅g,s⁆ ∧
        (W P).join (a * axis d).val.val 0 = (moved g).val + (moved g).val - 1 := by
  let z := fun a : A => (moved (r.proj a)).val
  have ct (i j : Fin 3) : Continuous (fun a => z a i j) := by
    have c : Continuous z := (continuous_apply (origin b T)).comp (top.continuous.comp cp)
    exact (continuous_apply j).comp ((continuous_apply i).comp c)
  let f := fun a => (z a 1 0,z a 0 2)
  let δ := fun a => N.re (z a 0 0)
  have nz : δ 1 ≠ 0 := by
    unfold δ z
    rw [map_one]
    change N.re 1 ≠ 0
    simpa using (Entries.scalar_re N 1).trans_ne (one_ne_zero : (1 : K) ≠ 0)
  have orbit (g : G) : f (r.incl g) =
      ((moved g).val 1 0,(moved g).val 0 2) := by
    unfold f z
    rw [r.left]
  have off (g : Γ) : f (ρ g) = (e.ι ((moved g).val 1 0),e.ι ((moved g).val 0 2)) :=
    Prod.ext (extend g _ _) (extend g _ _)
  have coeff (g : Γ) : δ (ρ g) = σ (M.re ((moved g).val 0 0)) := by
    unfold δ z
    rw [extend,e.real]
  obtain ⟨Z,op,acc,ok⟩ := C.select_from_action B b N T top cr cn r.incl ci
    (f := f) ((ct 1 0).prodMk (ct 0 2)) (δ := δ) (cr.comp (ct 0 0)) nz orbit e ρ
    (p := fun g => (moved g).val) (a := fun g i => M.re ((moved g).val i i))
    (u := weights d) (fun g => (moved g).property) moved_sq
    (fun g => Entries.scalar_entry M (moved g)) (moved_trace M) off coeff
  refine ⟨Z,op,acc,?_⟩
  intro g hg
  obtain ⟨P,mem⟩ := ok g hg
  rw [← agree P] at mem
  exact ⟨P,(W P).lift_commutator P.toPair.model M g hs mem⟩

end
end ACSP.Cayley.Double
