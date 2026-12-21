import ACSP.HamiltonCurve
import ACSP.OddDenominators

/-! # Changing the lattice of a power of the curve by an odd isogeny -/
namespace ACSP.Inversion
open HamiltonCurve
noncomputable section
variable {V A X : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup A] [AddCommGroup X]
    {q : V →+ A} {L : AddSubgroup V} {n : ℕ}


/-- The kernel of q is the old lattice. The same odd integer
clears both inclusions between it and the desired lattice L. -/
structure CommensurableAtOdd (q : V →+ A) (L : AddSubgroup V) (n : ℕ) : Prop where
  odd : Odd n
  forward : ∀ v, q v = 0 → n • v ∈ L
  backward : ∀ v ∈ L, q (n • v) = 0

def changeKernel (q : V →+ A) (L : AddSubgroup V) (n : ℕ) : AddSubgroup A :=
  (L.comap (n • AddMonoidHom.id V)).map q

namespace CommensurableAtOdd
variable (e : CommensurableAtOdd q L n)

omit [Module ℚ V] in
include e in
theorem killed {x : A} (h : x ∈ changeKernel q L n) : (n*n) • x = 0 := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [← map_nsmul,mul_smul]
  exact e.backward (n • v) hv

omit [Module ℚ V] in
include e in
theorem finite (torsion : ∀ m : ℕ, Odd m → {x : A | m • x = 0}.Finite) :
    (changeKernel q L n : Set A).Finite :=
  (torsion _ (e.odd.mul e.odd)).subset fun _ h => e.killed h

def transported (q : V →+ A) (n : ℕ) (φ : A →+ X) : V →+ X where
  toFun v := φ (q ((n : ℚ)⁻¹ • v))
  map_zero' := by simp
  map_add' x y := by rw [smul_add,map_add,map_add]

variable {φ : A →+ X} (ker : φ.ker = changeKernel q L n)

omit [Module ℚ V] in
include e in
theorem nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (OddIndex.nz ⟨n,e.odd⟩)

include e ker in
theorem kernel (v : V) : transported q n φ v = 0 ↔ v ∈ L := by
  change q ((n : ℚ)⁻¹ • v) ∈ φ.ker ↔ _
  rw [ker]
  have eq : n • ((n : ℚ)⁻¹ • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ e.nz]
  constructor
  · rintro ⟨w,hw,hq⟩
    have h : q ((n : ℚ)⁻¹ • v - w) = 0 := by rw [map_sub,hq,sub_self]
    have a := e.forward _ h
    rw [smul_sub,eq] at a
    exact (sub_add_cancel v (n • w)) ▸ (L.add_mem a (show n • w ∈ L from hw))
  exact fun h => ⟨_,show n • ((n : ℚ)⁻¹ • v) ∈ L by rwa [eq],rfl⟩

include e ker in
theorem covers (onto : Function.Surjective φ)
    (old : ∀ (m : ℕ), Odd m → ∀ x : A, m • x = 0 → x ∈ q.range)
    (m : ℕ) (odd : Odd m) (x : X) (hx : m • x = 0) : x ∈ (transported q n φ).range := by
  obtain ⟨y,rfl⟩ := onto x
  have hy : m • y ∈ changeKernel q L n := by
    rw [← ker,AddMonoidHom.mem_ker,map_nsmul,hx]
  obtain ⟨v,rfl⟩ := old _ ((e.odd.mul e.odd).mul odd) y (by rw [mul_smul]; exact e.killed hy)
  refine ⟨(n : ℚ) • v,?_⟩
  change φ (q ((n : ℚ)⁻¹ • (n : ℚ) • v)) = _
  rw [inv_smul_smul₀ e.nz]

omit [Module ℚ V] in
include e ker in
theorem return_map (onto : Function.Surjective φ) :
    ∃ ψ : X →+ A, ∀ x, φ (ψ x) = (n*n) • x := by
  let f := (n*n) • AddMonoidHom.id A
  have h : φ.ker ≤ f.ker := by
    rw [ker]
    exact fun _ hx => e.killed hx
  obtain ⟨u,hu⟩ := onto.hasRightInverse
  refine ⟨φ.liftOfRightInverse u hu ⟨f,h⟩,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := onto x
  rw [AddMonoidHom.liftOfRightInverse_comp_apply,← map_nsmul]
  rfl

end CommensurableAtOdd


end
end ACSP.Inversion

