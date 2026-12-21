import ACSP.SUnitSquareOrder

/-! # Counting square classes of even valuation outside S -/
namespace ACSP.SquareClasses
noncomputable section

open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]

variable {S : Set (HeightOneSpectrum (𝓞 K))}

theorem sUnit_mem (x : sUnits S) :
    squareClass K x.val ∈ selmerGroup (S := S) (K := K) (n := 2) := by
  apply (selmer_mem _ _).mpr
  intro v hv
  rw [x.property v hv,toAdd_one]
  exact Even.zero

theorem sUnit_square {x : Kˣ} (hx : x^2 ∈ sUnits S) : x ∈ sUnits S := by
  apply (sUnits_iff _ _).mpr
  intro v hv
  have e := (sUnits_iff _ _).mp hx v hv
  unfold ord at e ⊢
  rw [map_pow,toAdd_pow,nsmul_eq_mul,Nat.cast_ofNat] at e
  omega

/-- A class of even valuation outside S has an S-unit representative
when every divisor away from S can be prescribed. -/
theorem PrincipalAway.represent (h : PrincipalAway S) (x : Kˣ)
    (hx : x ∈ evenAway K S) :
    ∃ u : sUnits S, squareClass K u.val = squareClass K x := by
  obtain ⟨z,hz⟩ := h (fun v => ord v x / 2)
    ((ord_support x).mono fun _ hv => by simp [hv])
  have u : x / z^2 ∈ sUnits S := by
    apply (sUnits_iff _ _).mpr
    intro v hv
    have a := hz v hv
    obtain ⟨n,e⟩ := hx v hv
    unfold ord at a ⊢
    rw [map_div,map_pow,toAdd_div,toAdd_pow,nsmul_eq_mul,Nat.cast_ofNat]
    omega
  refine ⟨⟨_,u⟩,?_⟩
  change squareClass K (x / z^2) = _
  rw [map_div,map_pow,squareClass_sq,div_one]

theorem selmer_order (h : PrincipalAway S) (fin : S.Finite) :
    Nat.card (selmerGroup (S := S) (K := K) (n := 2)) =
      2 ^ (Nat.card (InfinitePlace K) + S.ncard) := by
  let A := selmerGroup (S := S) (K := K) (n := 2)
  let f : sUnits S →* A :=
    ((squareClass K).comp (sUnits S).subtype).codRestrict A sUnit_mem
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨u,hu⟩ := h.represent y ((selmer_mem _ _).mp hx)
    exact ⟨u,Subtype.ext hu⟩
  have ker : f.ker = (powMonoidHom 2 : sUnits S →* sUnits S).range := by
    apply le_antisymm
    · intro u hu
      have e : squareClass K u.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hu)
      obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff _).mp e
      change z^2 = u.val at hz
      exact ⟨⟨z,sUnit_square (hz.symm ▸ u.property)⟩,Subtype.ext hz⟩
    rintro _ ⟨u,rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    change squareClass K (u.val^2) = 1
    rw [map_pow,squareClass_sq]
  rw [← sUnit_order fin]
  unfold modSquares
  exact Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective f onto).symm.trans
    (QuotientGroup.quotientMulEquivOfEq ker)).toEquiv

end
end ACSP.SquareClasses

