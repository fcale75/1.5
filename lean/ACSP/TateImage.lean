import ACSP.IsotropicImage
import ACSP.PadicCharacter

/-! # Reduction of the image of an integral isogeny

The relation with the dual isogeny places pΛ inside BΛ. Thus membership
in BΛ can be tested after reduction. A prescribed vector in the reduced
image then gives a direct summand with elementary divisors 1 and p.
-/
namespace ACSP.Arithmetic.Dihedral.Tate
open Sp
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type}

def red (x : Vec I ℤ_[p]) : Vec I (ZMod p) := fun j => PadicInt.toZMod (x j)

theorem onto (z : Vec I (ZMod p)) : ∃ x, red x = z := by
  refine ⟨fun j => ((z j).val : ℤ_[p]),?_⟩
  ext j
  simp [red]

theorem same_red {x y : Vec I ℤ_[p]} (h : red x = red y) :
    ∃ z : Vec I ℤ_[p], x - y = (p : ℤ_[p]) • z := by
  have dv (j : I ⊕ I) : (p : ℤ_[p]) ∣ (x j - y j) :=
    Picard.residue_divisible _ (by rw [map_sub,sub_eq_zero]; exact congrFun h j)
  choose z hz using dv
  exact ⟨z,funext hz⟩

structure Isogeny (b : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)) where
  B : Vec I ℤ_[p] →ₗ[ℤ_[p]] Vec I ℤ_[p]
  C : Vec I ℤ_[p] →ₗ[ℤ_[p]] Vec I ℤ_[p]
  right : ∀ x, B (C x) = (p : ℤ_[p]) • x
  left : ∀ x, C (B x) = (p : ℤ_[p]) • x
  reduce : ∀ x, red (B x) = b (red x)

variable {b : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)} (T : Isogeny b)
    {i : I}

theorem Isogeny.injective : Function.Injective T.B := by
  intro x y eq
  have h := congrArg T.C eq
  rw [T.left,T.left] at h
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h

theorem Isogeny.mem_iff (x : Vec I ℤ_[p]) : x ∈ T.B.range ↔ red x ∈ b.range := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(T.reduce y).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := onto z
    obtain ⟨u,hu⟩ := same_red (x := x) ((T.reduce y).trans hz).symm
    exact ⟨T.C u + y,by rw [map_add,T.right,← hu,sub_add_cancel]⟩

variable [DecidableEq I]

def insertPair (i : I) (x : Vec I ℤ_[p]) (s t : ℤ_[p]) : Vec I ℤ_[p] :=
  fun j => if j = .inl i then s else if j = .inr i then t else x j

variable [Fintype I]

theorem Isogeny.second (h : Aligned b i) {x : Vec I ℤ_[p]} (hx : x ∈ T.B.range) :
    (p : ℤ_[p]) ∣ x (.inr i) :=
  Picard.residue_divisible _ (h.opposite ((T.mem_iff x).mp hx))

theorem Isogeny.replace (h : Aligned b i) {x : Vec I ℤ_[p]} (hx : x ∈ T.B.range)
    (s t : ℤ_[p]) (ht : (p : ℤ_[p]) ∣ t) : insertPair i x s t ∈ T.B.range := by
  rw [T.mem_iff]
  have hz := (T.mem_iff x).mp hx
  let c := PadicInt.toZMod s - red x (.inl i)
  have e : red (insertPair i x s t) = red x + c • Sp.basis (ZMod p) (.inl i) := by
    ext j
    by_cases l : j = .inl i
    · subst j
      simp [red,insertPair,c,Sp.basis]
    by_cases r : j = .inr i
    · subst j
      obtain ⟨w,rfl⟩ := ht
      have zero : PadicInt.toZMod (x (.inr i)) = 0 := h.opposite hz
      simp [red,insertPair,Sp.basis,zero]
    simp [red,insertPair,Sp.basis,l,r]
  rw [e]
  exact b.range.add_mem hz (b.range.smul_mem c h.contains)

end
end ACSP.Arithmetic.Dihedral.Tate
