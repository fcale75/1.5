import ACSP.LowerWildQuotient
import ACSP.OddFixedRank

/-! # Swan conductors from residual characteristic polynomials in dimension two -/
namespace ACSP.LocalInertia
open Matrix Hecke.Wild OddDivision
attribute [local instance] closureNorm ultra
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
local notation "L" => PadicAlgCl 2
variable (E : IntermediateField K (AlgebraicClosure K)) (u : AlgebraicClosure K) (i : ℕ)
    [FiniteDimensional K E] [IsGalois K E]
    {k : Type} [Field k]

omit [FiniteDimensional K E] in
theorem lower_columns (φ : wild K →* GL (Fin 2) k)
    (fac : ∀ g : wild K, (∀ x ∈ E, g.val x = x) → φ g = 1) :
    ∃ ψ : (lowerRestriction E u i).range →* GL (Fin 2) k,
      (∀ g : lowerSubgroup E u i, ψ ((lowerRestriction E u i).rangeRestrict g) = φ g.val) ∧
      (columns ψ).invariants = wildFixed φ (lowerWild E u i) := by
  let q := (lowerRestriction E u i).rangeRestrict
  let a := φ.comp (lowerSubgroup E u i).subtype
  have sur : Function.Surjective q := (lowerRestriction E u i).rangeRestrict_surjective
  have sub : q.ker ≤ a.ker := by
    intro g hg
    exact fac g.val ((lowerRestriction_ker E u i g).mp (congrArg Subtype.val
      (MonoidHom.mem_ker.mp hg)))
  let ψ := q.liftOfSurjective sur ⟨a,sub⟩
  have act (g : lowerSubgroup E u i) : ψ (q g) = φ g.val :=
    MonoidHom.liftOfRightInverse_comp_apply q _ (Function.rightInverse_surjInv sur) ⟨a,sub⟩ g
  refine ⟨ψ,act,?_⟩
  ext x
  rw [Representation.mem_invariants]
  constructor
  · intro h g hg
    let z : lowerSubgroup E u i := ⟨g,hg⟩
    have eq : (ψ (q z)).val *ᵥ x = x := h (q z)
    rw [act] at eq
    exact eq
  intro h g
  obtain ⟨y,rfl⟩ := sur g
  change (ψ (q y)).val *ᵥ x = x
  rw [act]
  exact h y.val y.property

variable [CharZero K] [CharP k 2] {p : ℕ}
    {π : order (PadicAlgCl 2) →+* k}
    {ρ : wild K →* GL (Fin 2) (PadicAlgCl 2)} {φ : wild K →* GL (Fin 2) k}
    (prime : p.Prime) (odd : Odd p) (unit : ∀ n : ℕ, ¬ p ∣ n → ‖(n:K)‖ = 1)
    (eq : ∀ g, ReducesPolynomial π (ρ g) (φ g))

include prime odd unit eq in
theorem lower_fixed_rank
    (hr : ∀ g : wild K, (∀ x ∈ E, g.val x = x) → ρ g = 1)
    (hf : ∀ g : wild K, (∀ x ∈ E, g.val x = x) → φ g = 1) :
    Module.finrank L (wildFixed ρ (lowerWild E u i)) =
      Module.finrank k (wildFixed φ (lowerWild E u i)) := by
  obtain ⟨A,ha,ea⟩ := lower_columns E u i ρ hr
  obtain ⟨B,hb,eb⟩ := lower_columns E u i φ hf
  let _ := Fintype.ofFinite (lowerRestriction E u i).range
  rw [← ea,← eb]
  apply fixed_rank_reduction (π := π) (lower_order E u i prime odd unit)
  intro g
  obtain ⟨x,rfl⟩ := (lowerRestriction E u i).rangeRestrict_surjective g
  rw [ha,hb]
  exact eq x.val

include prime odd unit eq in
theorem wildSum_reduce
    (hr : ∀ g : wild K, (∀ x ∈ E, g.val x = x) → ρ g = 1)
    (hf : ∀ g : wild K, (∀ x ∈ E, g.val x = x) → φ g = 1) (m : ℕ) :
    wildSum E u ρ m = wildSum E u φ m := by
  apply Finset.sum_congr rfl
  intro j _
  rw [lower_fixed_rank E u j prime odd unit eq hr hf]

variable {s : ℕ}

include prime odd unit eq in
theorem WildSwan.lift (torsion : ∀ g, ∃ m : ℕ, Odd m ∧ ρ g ^ m = 1)
    (h : WildSwan φ s) : WildSwan ρ s := by
  obtain ⟨M,z,m,fd,gal,hz,nz,lt,mx,hf,stop,sum⟩ := h
  have hr (g : wild K) (fix : ∀ x ∈ M, g.val x = x) : ρ g = 1 := by
    obtain ⟨n,hn,pow⟩ := torsion g
    exact (eq g).lift_identity hn pow (hf g fix)
  exact ⟨M,z,m,fd,gal,hz,nz,lt,mx,hr,stop,sum.trans
    (wildSum_reduce M z prime odd unit eq hr hf m).symm⟩

include prime odd unit eq in
theorem WildSwan.reduce (torsion : ∀ g, ∃ m : ℕ, Odd m ∧ φ g ^ m = 1)
    (h : WildSwan ρ s) : WildSwan φ s := by
  obtain ⟨M,z,m,fd,gal,hz,nz,lt,mx,hr,stop,sum⟩ := h
  have hf (g : wild K) (fix : ∀ x ∈ M, g.val x = x) : φ g = 1 := by
    obtain ⟨n,hn,pow⟩ := torsion g
    exact (eq g).reduce_identity hn pow (hr g fix)
  exact ⟨M,z,m,fd,gal,hz,nz,lt,mx,hf,stop,sum.trans
    (wildSum_reduce M z prime odd unit eq hr hf m)⟩

end
end ACSP.LocalInertia
