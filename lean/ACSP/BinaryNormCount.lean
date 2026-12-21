import ACSP.SquareNormDescent

/-! # A sufficient approximation theorem for the binary norm principle -/
namespace ACSP.QuadraticForms
noncomputable section

theorem restricted_norm {X Y I : Type} [Group X] [Group Y] [Finite I]
    (j : X →* Y) (n : Y →* X) (nontriv : ∃ a, a ≠ 1 ∧ j a = 1)
    (down : n.ker ≤ j.range)
    (A : Subgroup X) (B : Subgroup Y) [Finite A] [Finite B]
    (res : ∀ x, j x ∈ B ↔ x ∈ A) (norm : ∀ y ∈ B, n y ∈ A)
    (size : Nat.card A ^ 2 ≤ 2 ^ Nat.card I * (2 * Nat.card B))
    (G : I → Subgroup X) (nec : ∀ i, n.range ≤ G i)
    (realize : ∀ S : Set I, ∃ a : X, a ∈ A ∧ ∀ i, a ∈ G i ↔ i ∈ S)
    (x : X) (hx : x ∈ A) (pass : ∀ i, x ∈ G i) : x ∈ n.range := by
  let J : A →* B := ((j).comp A.subtype).codRestrict B
    (fun a => (res _).mpr a.property)
  let M : B →* A := (n.comp B.subtype).codRestrict A (fun b => norm b.val b.property)
  have killed : ∃ a, a ≠ 1 ∧ J a = 1 := by
    obtain ⟨a,ne,eq⟩ := nontriv
    exact ⟨⟨_,(res _).mp (eq.symm ▸ B.one_mem)⟩,
      fun e => ne (congrArg Subtype.val e),Subtype.ext eq⟩
  have descend : M.ker ≤ J.range := by
    intro y hy
    have h : y.val ∈ n.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
    obtain ⟨a,e⟩ := down h
    exact ⟨⟨a,(res _).mp (e.symm ▸ y.property)⟩,Subtype.ext e⟩
  let H (i : I) := (G i).comap A.subtype
  have necessary (i : I) : M.range ≤ H i := by
    rintro _ ⟨y,rfl⟩
    change n y.val ∈ G i
    have h : n y.val ∈ n.range := ⟨y.val,rfl⟩
    apply nec i
    exact h
  have patterns (S : Set I) : ∃ a : A, ∀ i, a ∈ H i ↔ i ∈ S := by
    obtain ⟨a,ha,e⟩ := realize S
    exact ⟨⟨_,ha⟩,e⟩
  have localTests (i : I) : (⟨_,hx⟩ : A) ∈ H i := pass i
  have goal : (⟨_,hx⟩ : A) ∈ M.range :=
    norm_of_tests J M killed descend size H necessary patterns localTests
  obtain ⟨y,hy⟩ := MonoidHom.mem_range.mp goal
  exact ⟨y.val,congrArg Subtype.val hy⟩

open SquareClasses
variable {F : Type} [Field F] {d : F} [Fact (∀ r : F, r^2 ≠ d+0*r)]
local notation "E" => QuadraticAlgebra F d 0
local notation "ι" => algebraMap F (E)
local notation "j" => fieldClasses (ι)
local notation "N" => QuadraticAlgebra.norm (R := F) (a := d) (b := 0)
def classNorm (d : F) [Fact (∀ r : F, r^2 ≠ d+0*r)] :
    Classes (QuadraticAlgebra F d 0) →* Classes F :=
  onClasses (F := QuadraticAlgebra F d 0) (L := F)
    (Units.map (QuadraticAlgebra.norm (R := F) (a := d) (b := 0)))

local notation "ν" => classNorm d

variable [CharZero F]

/-- The groups A and B will consist of classes with even valuations
outside S and the primes over S. The tests are indexed by the nonsplit
places of S, including real places, with one finite place omitted. -/
theorem binary_of_count {I : Type} [Finite I]
    (A : Subgroup (Classes F)) (B : Subgroup (Classes (E))) [Finite A] [Finite B]
    (res : ∀ x, (j) x ∈ B ↔ x ∈ A) (norm : ∀ y ∈ B, (ν) y ∈ A)
    (size : Nat.card A ^ 2 ≤ 2 ^ Nat.card I * (2 * Nat.card B))
    (L : I → Type) [∀ i, Field (L i)] (f : ∀ i, F →+* L i)
    (miss : ∀ i, ∃ t : (L i)ˣ, t ∉ binaryGroup (f i d))
    (approx : ∀ t : ∀ i, (L i)ˣ, ∃ a : Fˣ, squareClass F a ∈ A ∧
      ∀ i, Units.map (f i).toMonoidHom a * (t i)⁻¹ ∈ binaryGroup (f i d))
    (x : Fˣ) (hx : squareClass F x ∈ A)
    (pass : ∀ i, ∃ r s : L i, r^2 - f i d*s^2 = f i x.val) :
    ∃ r s : F, r^2-d*s^2 = x.val := by
  classical
  let G (i : I) := (binaryClasses (f i d)).comap (fieldClasses (f i))
  have mem (i : I) (a : Fˣ) :
      squareClass F a ∈ G i ↔ Units.map (f i).toMonoidHom a ∈ binaryGroup (f i d) :=
    binary_class_mem (f i d) (Units.map (f i).toMonoidHom a)
  have nd : d ≠ 0 := fun z => (Fact.out : ∀ r : F, r^2 ≠ d+0*r) 0 (by simp [z])
  have killed := defining_class (d := d) (Units.mk0 d nd) rfl
  have nec (i : I) : (ν).range ≤ G i :=
    le_trans (show (ν).range ≤ binaryClasses d from (binary_range (d := d)).le)
      (binary_map (f i) d)

  have patterns (S : Set I) : ∃ c : Classes F, c ∈ A ∧ ∀ i, c ∈ G i ↔ i ∈ S := by
    choose u hu using miss
    let t := fun i => if i ∈ S then (1 : (L i)ˣ) else u i
    obtain ⟨a,ha,h⟩ := approx t
    refine ⟨squareClass F a,ha,fun i => ?_⟩
    rw [mem]
    have e := (binaryGroup (f i d)).mul_mem_cancel_left (y := t i) (h i)
    rw [inv_mul_cancel_right] at e
    rw [e]
    by_cases hi : i ∈ S
    · exact iff_of_true (by simp [t,hi]) hi
    exact iff_of_false (by simpa [t,hi] using hu i) hi
  have yes (i : I) : squareClass F x ∈ G i :=
    (mem i x).mpr ((binary_mem (f i d) (Units.map (f i).toMonoidHom x)).mpr (pass i))
  have nontriv : ∃ c : Classes F, c ≠ 1 ∧ (j) c = 1 :=
    ⟨squareClass F (Units.mk0 d nd),killed⟩
  have down : (ν).ker ≤ (j).range := descend_class (d := d)
  have result := restricted_norm (X := Classes F) (Y := Classes (E)) (I := I)
    (j) (ν) nontriv down A B res norm size G nec patterns (squareClass F x) hx yes
  have eq : (ν).range = binaryClasses d := binary_range (d := d)
  exact (binary_mem d x).mp ((binary_class_mem d x).mp (eq.le result))

end
end ACSP.QuadraticForms

