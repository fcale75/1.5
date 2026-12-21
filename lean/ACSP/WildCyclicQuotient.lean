import ACSP.QuadraticReciprocity

/-! # Reduction to cyclic extensions of p-power degree

Taking the p-primary part of a character does not change the order
of any value on wild inertia at the auxiliary prime. Both primes of
the quadratic field above the place over 2 split in this quotient.
-/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain FiniteIdeles Arithmetic.FiniteIsometries
noncomputable section
variable {G W Y k : Type} [Group G] [TopologicalSpace G] [Group W] [Group Y] [Field k]
    {ε : Quadratic G} {N : Subgroup G} {r : Y →* G} {ξ : ε.ker →* kˣ}

/-- K cuts out a cyclic extension of the quadratic field. -/
structure CyclicAt (ε : Quadratic G) (N : Subgroup G) (r : Y →* G)
    (p : ℕ) (K : Subgroup ε.ker) [K.Normal] : Prop where
  opened : IsOpen (K : Set ε.ker)
  cyclic : IsCyclic (ε.ker ⧸ K)
  degree : ∃ n : ℕ, K.index = p^n
  unram : ∀ a : G, ∀ x : ε.ker, x.val ∈ N → MulAut.conjNormal a x ∈ K
  split : ∀ a : G, ∀ x : ε.ker, x.val ∈ r.range → MulAut.conjNormal a x ∈ K

theorem Anti.split_conjugate (h : Anti ε N r ξ) (a : G) (x : ε.ker)
    (hx : x.val ∈ r.range) : ξ (MulAut.conjNormal a x) = 1 := by
  by_cases ha : ε a = 1
  · let u : ε.ker := ⟨a,ha⟩
    have eq : MulAut.conjNormal a x = u*x*u⁻¹ := Subtype.ext rfl
    rw [eq,map_mul,map_inv,map_mul,h.trivial x hx,mul_one,mul_inv_cancel]
  rw [h.inv a ha,h.trivial x hx,inv_one]

theorem Anti.primary [CompactSpace ε.ker] (h : Anti ε N r ξ) {p : ℕ} (prime : p.Prime) :
    ∃ m : ℕ, ¬ p ∣ m ∧ CyclicAt ε N r p (ξ^m).ker := by
  have fin : Finite ξ.range := h.lc.range_finite.to_subtype
  obtain ⟨a,m,hm,card⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := ξ.range)).ne' p prime.ne_one
  let η := ξ^m
  have lc : IsLocallyConstant η := h.lc.comp (fun z => z^m)
  have fi : Finite η.range := lc.range_finite.to_subtype
  let e := QuotientGroup.quotientKerEquivRange η
  refine ⟨m,hm,lc.isOpen_fiber 1,isCyclic_of_injective e.toMonoidHom e.injective,
    ?_,fun g x hx => ?_,fun g x hx => ?_⟩
  · obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := η.range)
    have ord : orderOf z ∣ p^a := by
      obtain ⟨x,hx⟩ := η.rangeRestrict_surjective z
      apply orderOf_dvd_iff_pow_eq_one.mpr
      rw [← hx]
      apply Subtype.ext
      change (ξ x ^ m)^(p^a) = 1
      rw [← pow_mul,mul_comm,← card]
      exact congrArg Subtype.val (pow_card_eq_one' (x := ξ.rangeRestrict x))
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow prime).mp ord
    refine ⟨j,?_⟩
    rw [Subgroup.index_ker,← orderOf_eq_card_of_forall_mem_powers hz,hj]
  · rw [MonoidHom.mem_ker,MonoidHom.pow_apply,h.unram_conjugate g x hx,one_pow]
  rw [MonoidHom.mem_ker,MonoidHom.pow_apply,h.split_conjugate g x hx,one_pow]

variable {F : Type} [Field F] [NumberField F] {C : FiniteIdeles.Reciprocity F}
    {t : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem wild_order {A : Type} [Group A] (C : FiniteIdeles.Reciprocity F)
    (f : C.wild t →* A) (lc : IsLocallyConstant f) (w : C.wild t) :
    ∃ n, orderOf (f w) ∣ (below t)^n := by
  let J : OpenNormalSubgroup (C.wild t) := ⟨⟨f.ker,lc.isOpen_fiber 1⟩,f.normal_ker⟩
  obtain ⟨n,h⟩ := C.powers t (below t) (below_prime t) (below_mem t) J
  have eq := MonoidHom.mem_ker.mp (f.ker.pow_index_mem w)
  change f.ker.index = _ at h
  rw [map_pow,h] at eq
  exact ⟨n,orderOf_dvd_iff_pow_eq_one.mpr eq⟩

theorem wild_kernel {ε : Quadratic (Galois F)} (lc : IsLocallyConstant ε)
    (odd : below t ≠ 2) : C.wild t ≤ ε.ker := by
  intro x hx
  obtain ⟨n,dvd⟩ := wild_order C (ε.comp (C.wild t).subtype)
    (lc.comp_continuous continuous_subtype_val) ⟨x,hx⟩
  change orderOf (ε x) ∣ (below t)^n at dvd
  by_contra ne
  have two : orderOf (ε x) = 2 := by
    have aux : ∀ a : Multiplicative (ZMod 2), a^2 = 1 := by decide
    exact orderOf_eq_prime (aux _) ne
  rw [two] at dvd
  exact odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (below_prime t)).mp
    (Nat.prime_two.dvd_of_dvd_pow dvd)).symm

theorem wild_bound_of_cyclic {ε : Quadratic (Galois F)} (lc : IsLocallyConstant ε)
    (odd : below t ≠ 2) {r : Y →* Galois F} {N : Subgroup (Galois F)}
    {split : ∀ g, ε (C.decomposition t g) = 1} {atR : ∀ g, ε (r g) = 1}
    {d : ℕ} (bd : ∀ (K : Subgroup ε.ker) [K.Normal],
      CyclicAt ε N r (below t) K → K.index ≤ d) :
    WildBound k N (localWild C t) split atR := by
  have cp : CompactSpace ε.ker := isCompact_iff_compactSpace.mp (lc.isClosed_fiber 1).isCompact
  refine ⟨d,fun ξ h w hw => ?_⟩
  obtain ⟨m,hm,cyc⟩ := h.primary (below_prime t)
  let x := above ε (C.decomposition t) split w
  let j := Subgroup.inclusion (wild_kernel (C := C) lc odd)
  have ct : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨n,dv⟩ := wild_order C (ξ.comp j) (h.lc.comp_continuous ct)
    ⟨C.decomposition t w,hw⟩
  change orderOf (ξ x) ∣ (below t)^n at dv
  have cop : (orderOf (ξ x)).Coprime m :=
    Nat.Coprime.of_dvd_left dv (((below_prime t).coprime_iff_not_dvd.mpr hm).pow_left n)
  have exp := MonoidHom.mem_ker.mp ((ξ^m).ker.pow_index_mem x)
  rw [map_pow,MonoidHom.pow_apply] at exp
  have pos : 0 < (ξ^m).ker.index := by
    obtain ⟨a,ha⟩ := cyc.degree
    rw [ha]
    exact pow_pos (below_prime t).pos _
  change orderOf (ξ x) ≤ d
  rw [← cop.orderOf_pow]
  exact (Nat.le_of_dvd pos (orderOf_dvd_iff_pow_eq_one.mpr exp)).trans (bd _ cyc)

end
end ACSP.TwoLines
