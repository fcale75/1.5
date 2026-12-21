import ACSP.SquaresUnderReduction

/-! # The number of square classes of local units is at most twice the order modulo two -/
namespace ACSP.QuadraticForms
noncomputable section
open IsDiscreteValuationRing IsLocalRing SquareClasses
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    {π : R} (hp : Irreducible π)

include hp in
theorem roots_bound [Finite (R ⧸ Ideal.span {(2:R)})]
    (B : Subgroup (R ⧸ Ideal.span {2*π*2})ˣ) :
    Nat.card (powMonoidHom 2 : B →* B).ker ≤ 2 * Nat.card (R ⧸ Ideal.span {(2:R)}) := by
  let I := Ideal.span {2*π*2}
  let J := Ideal.span {(2:R)}
  let q := Ideal.Quotient.mk I
  let p := Ideal.Quotient.mk J
  choose r hr using (show ∀ x : R ⧸ J, ∃ z, p z = x from Ideal.Quotient.mk_surjective)
  let i : (powMonoidHom 2 : B →* B).ker → R ⧸ I := fun x => x.val.val.val
  let g : Bool × (R ⧸ J) → R ⧸ I := fun t => q ((if t.1 then 1 else -1) + 2 * π * r t.2)
  have hi : Function.Injective i := fun _ _ e => Subtype.ext (Subtype.ext (Units.ext e))
  have cover (x : (powMonoidHom 2 : B →* B).ker) : ∃ t, g t = i x := by
    obtain ⟨y,hy⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) (i x)
    have h : 2 * π * 2 ∣ y^2 - 1 := by
      rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
      change q (y^2 - 1) = 0
      rw [map_sub,map_pow,map_one,hy,sub_eq_zero]
      exact congrArg (fun z : B => z.val.val) (MonoidHom.mem_ker.mp x.property)
    obtain ⟨b,hb⟩ : ∃ b : Bool, 2 * π ∣ y - (if b then 1 else -1) := by
      rcases root_congruence hp h with d|d
      · exact ⟨true,d⟩
      exact ⟨false,by simpa using d⟩
    obtain ⟨z,hz⟩ := hb
    have hd : 2 ∣ r (p z) - z := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hr (p z)))
    obtain ⟨a,ha⟩ := hd
    refine ⟨(b,p z),?_⟩
    rw [← hy]
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨a,?_⟩
    dsimp only
    linear_combination 2*π*ha - hz
  simpa [J] using count_by_representatives i hi g cover

include hp in
theorem unit_bound [HenselianRing R (maximalIdeal R)] [Finite (R ⧸ Ideal.span {2*π*2})]
    [Finite (R ⧸ Ideal.span {(2:R)})] :
    0 < modSquares Rˣ ∧ modSquares Rˣ ≤ 2 * Nat.card (R ⧸ Ideal.span {(2:R)}) := by
  let I := Ideal.span {2*π*2}
  let f := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have small : f.ker ≤ (powMonoidHom 2 : Rˣ →* Rˣ).range := by
    intro u hu
    have h : Ideal.Quotient.mk I u.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hu)
    rw [← map_one (Ideal.Quotient.mk I),Ideal.Quotient.eq,Ideal.mem_span_singleton] at h
    obtain ⟨x,hx⟩ := square_congruence hp h
    have ux := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hx.symm ▸ u.isUnit : IsUnit (x^2))
    exact ⟨ux.unit,Units.ext (by change ux.unit.val ^ 2 = u.val; exact hx)⟩
  obtain ⟨pos,le⟩ := reduction_squares f small
  exact ⟨pos,le.trans (roots_bound hp f.range)⟩

end
end ACSP.QuadraticForms
