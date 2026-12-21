import ACSP.BallSelection
import ACSP.SquareClasses

/-!
# Choosing one normalized parameter in each square class

For a nonzero a the compact set of y with a y² integral is a
principal fractional ideal. Replacing a by a times the square
of a generator normalizes this ideal to the integers. A shortest
finite list of normalized representatives has no repetitions.
-/
namespace ACSP.Balls
open Sp Filter Topology
noncomputable section
variable {P k : Type} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    {ψ : P → kˣ} (d : CharacterData ψ) (cl : IsClopen (d.O : Set P))

include cl in
theorem normalize {a : P} (na : a ≠ 0) :
    ∃ s : P, s ≠ 0 ∧ ∀ y, a*s^2*y^2 ∈ d.O ↔ y ∈ d.O := by
  classical
  let S := {y : P | a*y^2 ∈ d.O}
  have cp : IsCompact (d.O : Set P) := isCompact_iff_compactSpace.mpr d.compact
  have closed : IsClosed S := cl.1.preimage (show Continuous (fun y : P => a*y^2) by fun_prop)
  have compact : IsCompact S := by
    refine (cp.union (cp.image (continuous_const.mul continuous_id :
      Continuous (fun y : P => a⁻¹*y)))).of_isClosed_subset closed ?_
    intro y hy
    rcases d.valuation y with m|m
    · exact Or.inl m
    right
    by_cases z : y = 0
    · exact ⟨0,d.O.zero_mem,by simp [z]⟩
    refine ⟨a*y,?_,inv_mul_cancel_left₀ na y⟩
    have h := d.O.mul_mem (show a*y^2 ∈ d.O from hy) m
    rwa [pow_two,mul_assoc, mul_inv_cancel_right₀ z] at h
  obtain ⟨w,hw,nw⟩ : ∃ w ∈ S, w ≠ 0 := by
    have near : S ∈ 𝓝 (0:P) := (cl.2.preimage (show Continuous (fun y : P => a*y^2)
      by fun_prop)).mem_nhds (by simp)
    obtain ⟨n,mem⟩ := (d.lim.eventually (eventually_mem_set.mpr near)).exists
    exact ⟨_,mem,pow_ne_zero _ d.nz⟩
  let U := fun x : P => {y : P | x⁻¹ * y ∈ d.O}
  let J := {x : P // x ∈ S ∧ x ≠ 0}
  have op (x : J) : IsOpen (U x.val) :=
    cl.2.preimage (show Continuous (fun y : P => x.val⁻¹*y) by fun_prop)
  have sub : S ⊆ ⋃ x : J, U x.val := by
    intro y hy
    by_cases h : y = 0
    · exact Set.mem_iUnion.mpr ⟨⟨w,hw,nw⟩,by simp [U,h]⟩
    exact Set.mem_iUnion.mpr ⟨⟨y,hy,h⟩,by simp [U,h]⟩
  obtain ⟨L,cover⟩ := compact.elim_finite_subcover (fun x : J => U x.val) op sub
  obtain ⟨i,mi,_⟩ := Set.mem_iUnion₂.mp (cover hw)
  obtain ⟨j,nj,largest⟩ := Picard.largest d.valuation (fun x : L => x.val.val)
    (⟨i,mi⟩ : L) i.property.2
  let s := j.val.val
  refine ⟨s,nj,fun y => ?_⟩
  constructor
  · intro h
    have m : s*y ∈ S := by change a*(s*y)^2 ∈ d.O; rwa [mul_pow,← mul_assoc]
    obtain ⟨x,mx,hx⟩ := Set.mem_iUnion₂.mp (cover m)
    have b := d.O.mul_mem (largest ⟨x,mx⟩) (show x.val⁻¹*(s*y) ∈ d.O from hx)
    change s⁻¹*x.val*(x.val⁻¹*(s*y)) ∈ d.O at b
    rwa [mul_assoc,mul_inv_cancel_left₀ x.property.2,inv_mul_cancel_left₀ nj] at b
  intro h
  exact d.O.mul_mem j.val.property.1 (d.O.pow_mem h _)

structure Representatives (O : Subring P) where
  values : Finset P
  nonzero : ∀ u ∈ values, u ≠ 0
  normal : ∀ u ∈ values, ∀ y, u*y^2 ∈ O ↔ y ∈ O
  covers : ∀ b : P, b ≠ 0 → ∃ j : values, ∃ s, s ≠ 0 ∧ b = j.val * s^2
  distinct : ∀ i j : values, i ≠ j → ∀ a b : P, a ≠ 0 → b ≠ 0 → i.val*a^2 ≠ j.val*b^2

include cl in
theorem representatives (A : Finset P) (nz : ∀ a ∈ A, a ≠ 0)
    (all : ∀ b : P, b ≠ 0 → ∃ a ∈ A, ∃ s, s ≠ 0 ∧ b = a*s^2) :
    Nonempty (Representatives d.O) := by
  classical
  let Good := fun B : Finset P => (∀ u ∈ B, u ≠ 0) ∧ (∀ u ∈ B, ∀ y, u*y^2 ∈ d.O ↔ y ∈ d.O) ∧
    ∀ b : P, b ≠ 0 → ∃ a ∈ B, ∃ s, s ≠ 0 ∧ b = a*s^2
  have yes : ∃ n, ∃ B : Finset P, B.card = n ∧ Good B := by
    choose t nt scale using fun a : A => normalize d cl (nz _ a.property)
    let f := fun a : A => a.val * (t a)^2
    refine ⟨_,Finset.univ.image f,rfl,?_,?_,?_⟩
    · intro u hu
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
      exact mul_ne_zero (nz _ a.property) (pow_ne_zero _ (nt a))
    · intro u hu
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
      exact scale a
    intro b nb
    obtain ⟨a,ha,s,ns,eq⟩ := all b nb
    let j : A := ⟨a,ha⟩
    refine ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      s/t j,div_ne_zero ns (nt j),?_⟩
    change b = a * (t j)^2 * (s / t j)^2
    rw [div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (nt j)),eq]
  obtain ⟨B,card,nonzero,norm,cover⟩ := Nat.find_spec yes
  refine ⟨B,nonzero,norm,?_,?_⟩
  · intro b nb
    obtain ⟨a,ha,h⟩ := cover b nb
    exact ⟨⟨a,ha⟩,h⟩
  intro i j diff a b ha hb eq
  have good : Good (B.erase i.val) := by
    refine ⟨fun _ h => nonzero _ (Finset.mem_of_mem_erase h),
      fun _ h => norm _ (Finset.mem_of_mem_erase h),?_⟩
    intro x nx
    obtain ⟨u,hu,s,ns,e⟩ := cover x nx
    by_cases ui : u = i.val
    · refine ⟨j.val,Finset.mem_erase.mpr ⟨fun h => diff (Subtype.ext h.symm),j.property⟩,
        b/a*s,mul_ne_zero (div_ne_zero hb ha) ns,?_⟩
      rw [e,ui,mul_pow,div_pow,← mul_assoc,← mul_div_assoc,← eq,mul_div_cancel_right₀ _
        (pow_ne_zero _ ha)]
    exact ⟨u,Finset.mem_erase.mpr ⟨ui,hu⟩,s,ns,e⟩
  have bound := Nat.find_min' yes (m := (B.erase i.val).card) ⟨_,rfl,good⟩
  rw [← card] at bound
  exact (not_lt_of_ge bound) (Finset.card_erase_lt_of_mem i.property)

theorem local_representatives {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    [CompleteSpace F] {χ : F → kˣ} (D : CharacterData χ) (openO : IsClopen (D.O : Set F)) :
    Nonempty (Representatives D.O) := by
  obtain ⟨A,nz,all⟩ := LocalPower.square_classes F
  exact representatives D openO A nz all

end
end ACSP.Balls
