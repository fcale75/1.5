import ACSP.PrimeOfEmbedding

/-! # The local Galois image is the full stabilizer of the prime

An element fixed by the image lies in the base completion. Approximate
it there by a global scalar. An automorphism moving the element must
then change the prime, as witnessed by a suitable rescaling of the error.
-/
namespace ACSP.LocalIndex
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Arithmetic.FiniteIsometries
open LocalInertia TwoLines.PrimeGenerator SquareClasses IntermediateField MulAction
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalInertia.closureNorm LocalInertia.ultra primeAction
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    (v : HeightOneSpectrum (𝓞 E))
local notation "K" => v.adicCompletion E
local notation "Ω" => AlgebraicClosure (v.adicCompletion E)
local notation "Γ" => Gal(AlgebraicClosure (v.adicCompletion E)/v.adicCompletion E)
variable (j : L →+* AlgebraicClosure (v.adicCompletion E))
    (base : ∀ x, j (algebraMap E L x) =
      algebraMap (v.adicCompletion E) (AlgebraicClosure (v.adicCompletion E)) (algebraMap E _ x))

include base in
theorem fixed_at_prime (s : Gal(L/E)) (hs : conjugatePrime s.toRingEquiv (primeOf v j) = primeOf v j)
    (x : L) (a : K) (ha : algebraMap K Ω a = j x) : s x = x := by
  by_contra ne
  let p := below v
  have sm : ‖(p : Ω)‖ < 1 := by
    rw [← map_natCast (algebraMap K Ω),norm_base]
    exact small_prime v
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr (j.injective.ne ne)) sm
  have pos : 0 < ‖(p : Ω)‖^n :=
    pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (below_prime v).ne_zero)) _
  obtain ⟨b,hb⟩ := (denseRange_algebraMap E v).exists_dist_lt a pos
  let c := algebraMap E L b
  have close : dist (j x) (j c) < ‖(p : Ω)‖^n := by
    unfold c
    rw [base,← ha,dist_eq_norm,← map_sub,norm_base,← dist_eq_norm]
    exact hb
  have far : ‖(p : Ω)‖^n < dist (j (s x)) (j c) := by
    have le := IsUltrametricDist.dist_triangle_max (j (s x)) (j c) (j x)
    rw [dist_comm (j c)] at le
    exact (lt_max_iff.mp (hn.trans_le le)).resolve_right close.not_gt
  let j' := j.comp s.toRingEquiv.toRingHom
  have eq : primeOf v j' = primeOf v j := by
    refine Eq.trans ?_ hs
    apply asIdeal_injective
    ext
    rfl
  apply prime_separate v j' (j' := j) (x := (x-c)/(p:L)^n) _ _ eq
  · have hc : j' c = j c := congrArg j (s.commutes b)
    rw [map_div₀,map_sub,map_pow,map_natCast,hc,norm_div,norm_pow,one_lt_div pos,← dist_eq_norm]
    exact far
  rw [map_div₀,map_sub,map_pow,map_natCast,norm_div,norm_pow,div_lt_one pos,← dist_eq_norm]
  exact close

include base in
theorem image_card [IsGalois E L] (ρ : Γ →* Gal(L/E)) (act : ∀ g x, j (ρ g x) = g (j x)) :
    Nat.card ρ.range = placeDegree L v := by
  let S : Set (HeightOneSpectrum (𝓞 E)) := Set.univ
  let w : primesAbove L S := ⟨primeOf v j,Set.mem_univ _⟩
  have eq : ρ.range = stabilizer Gal(L/E) w := by
    ext s
    rw [← Subgroup.inv_mem_iff (x := s) (H := ρ.range)]
    change s⁻¹ ∈ ρ.range ↔ s • w = w
    constructor
    · rintro ⟨g,hg⟩
      apply Subtype.ext
      apply asIdeal_injective
      ext a
      change ‖j (s⁻¹ (algebraMap (𝓞 L) L a))‖ < 1 ↔ ‖j (algebraMap (𝓞 L) L a)‖ < 1
      rw [← hg,act,norm_act]
    intro hs
    rw [← fixingSubgroup_fixedField ρ.range]
    apply (mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    have fix : ∀ g : Γ, g (j x) = j x := by
      intro g
      rw [← act,(mem_fixedField_iff _ _).mp hx (ρ g) ⟨g,rfl⟩]
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fix
    exact fixed_at_prime v j base s⁻¹ (congrArg Subtype.val hs) x a ha
  rw [eq,(finite_fibers S).size]
  change placeDegree L ((primeOf v j).under (𝓞 E)) = _
  rw [prime_under v j base]

end
end ACSP.LocalIndex
