import ACSP.PrincipalFixedCyclic

/-! # The Hecke ideal of any nonzero fixed vector is already maximal

On the fixed vectors Schur's argument uses admissibility. An eigenvector
generates all fixed vectors under the Hecke algebra, so each central
element acts by a single scalar. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction ClassSet Weil Generation
noncomputable section
variable {I k V : Type} [Field k] [AddCommGroup V] [Module k V] {t : ℕ} [Fact t.Prime]
    [Fintype I] (q : ℕ) (σ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
local notation "G" => GroupAt ℚ_[t] I
local notation "J" => fullLevel t I q
local notation "M" => ((G) ⧸ J) →₀ k
local notation "H" => hecke (J) k
local notation "Zq" => Subring.center (H)
local notation "δ" => origin t I k q
local notation "L" => fixedSpace σ (J)

variable (tk : (t:k) ≠ 0) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (ad : Admissible σ) [IsAlgClosed k]

include tk irr ad in
theorem fixedOperator_scalar (v : L) (nv : v ≠ 0) (z : Zq) :
    ∃ c : k, ∀ w : L, fixedOperator q σ z.val w = c • w := by
  let U : OpenSubgroup (G) := ⟨J,full_open q⟩
  have : FiniteDimensional k (L) :=
    ad U (isCompact_iff_compactSpace.mpr (full_compact q))
  have : Nontrivial (L) := ⟨⟨v,0,nv⟩⟩
  obtain ⟨c,hc⟩ := (fixedOperator q σ z.val).exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  refine ⟨c,fun w => ?_⟩
  obtain ⟨u,rfl⟩ := fixedOperator_cyclic q σ tk irr x hx.2 w
  rw [← fixedOperator_mul,Subring.mem_center_iff.mp z.property u,
    fixedOperator_mul,hx.apply_eq_smul,map_smul]

include tk irr ad in
theorem fixedCentralCharacter (v : L) (nv : v ≠ 0) :
    ∃ χ : (Zq) →+* k, ∀ z w, fixedOperator q σ z.val w = χ z • w := by
  choose c hc using fun z => fixedOperator_scalar q σ tk irr ad v nv z
  have inj := smul_left_injective k nv
  refine ⟨{ toFun := c
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_ },hc⟩
  · apply inj
    dsimp only
    rw [← hc,one_smul]
    exact Subtype.ext (origin_eval σ (fixedProof q σ v))
  · intro a b
    apply inj
    dsimp only
    rw [← hc,mul_smul]
    change fixedOperator q σ (a.val*b.val) v = _
    rw [fixedOperator_mul,hc,hc]
    exact smul_comm _ _ _
  · apply inj
    dsimp only
    rw [← hc,zero_smul]
    apply Subtype.ext
    exact map_zero (evaluate σ (fixedProof q σ v))
  · intro a b
    apply inj
    dsimp only
    rw [← hc,add_smul,← hc,← hc]
    apply Subtype.ext
    exact map_add (evaluate σ (fixedProof q σ v)) (a.val.val (δ)) (b.val.val (δ))

include tk irr ad in
theorem vectorIdeal_maximal (F : Type) [Field F] [Finite F] [Algebra F k]
    [Algebra.IsAlgebraic F k] {y : V} (fix : ∀ g ∈ J, σ g y = y) (ny : y ≠ 0) :
    (vectorIdeal q σ fix).IsMaximal := by
  let v : L := ⟨y,fix⟩
  have nv : v ≠ 0 := fun e => ny (congrArg Subtype.val e)
  obtain ⟨χ,act⟩ := fixedCentralCharacter q σ tk irr ad v nv
  have eq : vectorIdeal q σ fix = RingHom.ker χ := by
    ext z
    rw [mem_vectorIdeal,RingHom.mem_ker]
    have h : evaluate σ fix (z.val.val (δ)) = χ z • y :=
      congrArg Subtype.val (act z v)
    rw [h,smul_eq_zero,or_iff_left ny]
  rw [eq]
  exact evaluation_maximal F χ

end
end ACSP.Picard.Sim.Ball
