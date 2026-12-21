import ACSP.ColumnTopology

/-!
# Moving the first point by local elements of the Albert group -/
namespace ACSP.Cayley.Double.Coordinates
open Matrix Hermitian Filter Topology
open scoped Matrix
noncomputable section

variable {K D O : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Ring D] [StarRing D] [Algebra K D] [TopologicalSpace D] [IsTopologicalRing D]
    [ContinuousSMul K D] [ContinuousStar D] [T2Space D] [FiniteDimensional K D]
    [NoZeroDivisors D] [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O]
    (B : QuaternionModel K D) (C : Coordinates K D O) (d : Kˣ) (M : Composition K O)
local notation "H" => gram (D := D) (d : K)


variable [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul K O]
    (S : ScalarStar K O)
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S

omit [NoZeroDivisors D] [Nontrivial O] in
theorem continuous_subgroup [TopologicalSpace G]
    (top : IsInducing (fun g : G => fun p : J => (g.val p).val)) :
    Continuous (C.subgroup B d S) := by
  let f : (Mat D × Col D) →ₗ[K] Mat O :=
    { toFun := C.encode (d:K)
      map_add' := C.encode_add
      map_smul' := C.encode_smul B }
  have cont : Continuous f := f.continuous_of_finiteDimensional
  have a := (column_topology (D := D) d).continuous
  have b : Continuous (fun g : isometries H => g.val.inv) := by
    simp_rw [← inverse_formula d]
    exact (continuous_const.mul a.matrix_conjTranspose).mul continuous_const
  apply top.continuous_iff.mpr
  apply continuous_pi
  intro x
  exact cont.comp (((a.mul continuous_const).mul b).prodMk (a.matrix_mulVec continuous_const))

omit [NoZeroDivisors D] [Nontrivial O] [CompleteSpace K] [TopologicalSpace D]
  [IsTopologicalRing D] [ContinuousSMul K D] [ContinuousStar D] [T2Space D] [FiniteDimensional K D]
  [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul K O] [CharZero K]
  [IsScalarTower K O O] [SMulCommClass K O O] in
theorem first_mem : SelfAdjoint (weights d) (Double.first O) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Double.first]

def base (d : Kˣ) (S : ScalarStar K O) : space (weights d) S := ⟨Double.first O,first_mem d⟩

omit [NoZeroDivisors D] [Nontrivial O] [CompleteSpace K] [TopologicalSpace D]
  [IsTopologicalRing D] [ContinuousSMul K D] [ContinuousStar D] [T2Space D] [FiniteDimensional K D]
  [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul K O] in
theorem on_base (g : isometries H) :
    ((C.subgroup B d S g).val (base d S)).val =
      C.join (conjugate g.val (Double.first D)) 0 := by
  have e : C.join (Double.first D) 0 = Double.first O := by
    ext i j
    apply C.pair.injective
    rw [C.join_pair]
    fin_cases i <;> fin_cases j <;> simp [Double.first,C.unit]
  have h : SelfAdjoint (weights d) (C.join (Double.first D) 0) := e.symm ▸ first_mem d
  have eq : base d S = ⟨C.join (Double.first D) 0,h⟩ := Subtype.ext e.symm
  rw [eq]
  exact C.on_quaternionic B d g _ h

include B C in
theorem force_from_action [TopologicalSpace G]
    (top : IsInducing (fun g : G => fun p : J => (g.val p).val))
    (cr : Continuous M.re) (cn : Continuous M.norm)
    {A : Type} [Group A] [TopologicalSpace A] (ι : G →* A) (cont : Continuous ι)
    {f : A → O × O} (ct : Continuous f) {δ : A → K} (cd : Continuous δ) (nd : δ 1 ≠ 0)
    (orbit : ∀ g : G, let p := (g.val (base d S)).val
      f (ι g) = (p 1 0,p 0 2)) :
    ∃ Z : Set A, IsOpen Z ∧ (1 : A) ∈ closure Z ∧
      ∀ a ∈ Z, δ a ≠ 0 ∧ M.division (f a).1 (f a).2 := by
  let η := ι.comp (C.subgroup B d S)
  have c : Continuous η := cont.comp (C.continuous_subgroup B d S top)
  apply C.force B d M cr cn ct cd nd η (column_small d c (map_one η))
  intro g
  rw [show η g = ι (C.subgroup B d S g) from rfl,orbit]
  dsimp only
  rw [C.on_base B d S]
  rfl

include B C in
theorem select_from_action [TopologicalSpace G]
    (top : IsInducing (fun g : G => fun p : J => (g.val p).val))
    (cr : Continuous M.re) (cn : Continuous M.norm)
    {A : Type} [Group A] [TopologicalSpace A] (ι : G →* A) (cont : Continuous ι)
    {f : A → O × O} (ct : Continuous f) {δ : A → K} (cd : Continuous δ) (nd : δ 1 ≠ 0)
    (orbit : ∀ g : G, let p := (g.val (base d S)).val
      f (ι g) = (p 1 0,p 0 2))
    {F V Γ : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    {C₀ : Composition F V} {σ : F →+* K} (e : Composition.Extension C₀ M σ)
    (ρ : Γ → A) {p : Γ → Mat V} {a : Γ → Fin 3 → F} {u : Fin 3 → Fˣ}
    (herm : ∀ g, SelfAdjoint u (p g)) (idp : ∀ g, p g * p g = p g)
    (diag : ∀ g i, p g i i = a g i • (1 : V)) (tr : ∀ g, a g 0 + a g 1 + a g 2 = 1)
    (off : ∀ g, f (ρ g) = (e.ι (p g 1 0),e.ι (p g 0 2)))
    (first : ∀ g, δ (ρ g) = σ (a g 0)) :
    ∃ Z : Set A, IsOpen Z ∧ (1 : A) ∈ closure Z ∧ ∀ g, ρ g ∈ Z →
      ∃ P : Composition.Subplane C₀ σ, ∀ i j, p g i j ∈ LinearMap.range P.toPair.map := by
  obtain ⟨Z,oz,acc,ok⟩ := C.force_from_action B d M S top cr cn ι cont ct cd nd orbit
  refine ⟨Z,oz,acc,?_⟩
  intro g hg
  obtain ⟨n,div⟩ := ok (ρ g) hg
  rw [first] at n
  rw [off] at div
  obtain ⟨h,k,r⟩ := e.parameters div
  have ne : a g 0 ≠ 0 := fun z => n (by rw [z,map_zero])
  exact ⟨⟨C₀.generators _ _ h,h,k,r⟩,(C₀.point (herm g) (idp g) (diag g) (tr g) ne h k).2⟩

end
end ACSP.Cayley.Double.Coordinates
