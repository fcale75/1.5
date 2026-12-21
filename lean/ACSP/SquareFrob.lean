import ACSP.UnramifiedValues

/-!
# Detecting a nonsquare at a good prime

A local square forces Frobenius to fix a square root. The same
holds throughout its conjugacy class. Density then implies that
being a square at every good prime forces a global square.
-/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain SquareClasses
noncomputable section

variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [IsAlgClosed Ω] {frob : Q → Gal(Ω/K)} {good : Set Q} {prime : Q → ℕ}
    {M : Q → Type} [∀ q, CommGroup (M q)] {loc : ∀ q, Kˣ →* M q}

def SquareFrob (frob : Q → Gal(Ω/K)) (good : Set Q) (loc : ∀ q, Kˣ →* M q) : Prop :=
  ∀ q ∈ good, ∀ a : Kˣ, IsSquare (loc q a) →
    ∀ y : Ω, y^2 = algebraMap K Ω (a : K) → frob q y = y

theorem DegreeOneDense.square (dense : DegreeOneDense frob good prime)
    (fix : SquareFrob frob good loc) (a : Kˣ) (h : ∀ q ∈ good, IsSquare (loc q a)) :
    IsSquare a := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (a : K))
    (by decide : 0 < 2)
  let H := MulAction.stabilizer Gal(Ω/K) x
  have cl : IsClosed (H : Set Gal(Ω/K)) :=
    H.isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral x)
  have inv : x ∈ Set.range (algebraMap K Ω) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    suffices g ∈ (H : Set Gal(Ω/K)) from MulAction.mem_stabilizer_iff.mp this
    apply (closure_minimal _ cl) (dense ∅ Set.finite_empty g)
    rintro f ⟨q,hq,_,hc⟩
    obtain ⟨s,hs⟩ := isConj_iff.mp hc
    have sq : (s x)^2 = algebraMap K Ω (a : K) := by rw [← map_pow,hx,s.commutes]
    have eq := fix q hq a (h q hq) _ sq
    rw [← hs,AlgEquiv.mul_apply,AlgEquiv.mul_apply] at eq
    apply MulAction.mem_stabilizer_iff.mpr
    exact s.injective (by simpa using eq)
  obtain ⟨b,rfl⟩ := inv
  rw [← map_pow] at hx
  have sq := (algebraMap K Ω).injective hx
  have nz : b ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at sq
    exact a.ne_zero sq.symm
  exact (isSquare_iff_exists_sq a).mpr ⟨Units.mk0 b nz,Units.ext sq.symm⟩

variable [NumberField K]

def SquareTests (loc : ∀ q, Kˣ →* M q) (B : Set Q) : Prop :=
  ∀ a ∈ evenAway K (∅ : Set (HeightOneSpectrum (𝓞 K))),
    (∀ q ∈ B, IsSquare (loc q a)) → IsSquare a

theorem DegreeOneDense.tests (dense : DegreeOneDense frob good prime)
    (fix : SquareFrob frob good loc) :
    ∃ B : Set Q, B.Finite ∧ B ⊆ good ∧ SquareTests loc B := by
  let A := evenAway K (∅ : Set (HeightOneSpectrum (𝓞 K)))
  let L := squareClass K '' A \ {1}
  have fin : L.Finite := (number_field (K := K)
    (C := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)
    (squareClass K) (squareClass_sq (K := K)) Set.finite_empty).sdiff
  have witness (x : L) : ∃ q ∈ good, ∀ a : Kˣ, squareClass K a = x.val →
      ¬ IsSquare (loc q a) := by
    obtain ⟨b,_,hb⟩ := x.property.1
    have fail : ¬∀ q ∈ good, IsSquare (loc q b) := by
      intro all
      obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp (dense.square fix b all)
      apply x.property.2
      change x.val = 1
      rw [← hb,hu,map_pow,squareClass_sq]
    push Not at fail
    obtain ⟨q,hq,nq⟩ := fail
    refine ⟨q,hq,fun a ha h => nq ?_⟩
    obtain ⟨u,hu⟩ := QuotientGroup.eq.mp (ha.trans hb.symm)
    change u ^ 2 = a⁻¹ * b at hu
    have eq : b = a * u^2 := by rw [hu,mul_inv_cancel_left]
    rw [eq,map_mul,map_pow]
    exact h.mul ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩)
  let _ := fin.fintype
  choose q goodq detect using witness
  refine ⟨Set.range q,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact goodq x
  intro a ha test
  by_cases e : squareClass K a = 1
  · obtain ⟨u,hu⟩ := (QuotientGroup.eq_one_iff _).mp e
    exact (isSquare_iff_exists_sq a).mpr ⟨u,hu.symm⟩
  let x : L := ⟨squareClass K a,⟨a,ha,rfl⟩,e⟩
  exact (detect x a rfl (test _ ⟨x,rfl⟩)).elim

/- A local embedding taking the Frobenius action to an automorphism
over the local field suffices. Only pointwise fixation of the local
multiplicative group by that automorphism is used. -/
omit [IsGalois K Ω] [IsAlgClosed Ω] [NumberField K] in
theorem squareFrob_of_embedding
    (L : Q → Type) [∀ q, Field (L q)] (ι : ∀ q, Ω →+* L q)
    (j : ∀ q, M q →* (L q)ˣ) (σ : ∀ q, L q ≃+* L q)
    (base : ∀ q ∈ good, ∀ a : Kˣ, ι q (algebraMap K Ω a.val) = (j q (loc q a)).val)
    (action : ∀ q ∈ good, ∀ x, ι q (frob q x) = σ q (ι q x))
    (triv : ∀ q ∈ good, ∀ u, σ q (j q u).val = (j q u).val) :
    SquareFrob frob good loc := by
  intro q hq a ha y hy
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp ha
  have sq : (ι q y)^2 = (j q u).val^2 := by
    rw [← map_pow,hy,base q hq,hu,map_pow,Units.val_pow_eq_pow_val]
  apply (ι q).injective
  rw [action q hq]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with e|e
  · rw [e,triv q hq]
  rw [e,map_neg,triv q hq]

end
end ACSP.TwoLines
