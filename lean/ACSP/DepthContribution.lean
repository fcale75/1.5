import ACSP.DepthOrbit

/-! # An odd-period difference at depth one forces an odd-valuation constituent

Take the cyclic span of the difference. Every map on this span
is determined by the generator, so any nonzero simple quotient
already has a fixed vector at the first depth.
-/
namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Weil
variable {V : Type} [AddCommGroup V] [Module k V]
    (ρ : GroupSp I (v.adicCompletion F) →* V ≃ₗ[k] V)
    (U : Submodule k V)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
variable (avg : Average (v.adicCompletionIntegers F).toSubring π ρ)
    (fin : ∀ j : ℕ, 0 < j →
      FiniteDimensional k (fixedSpace (v.adicCompletionIntegers F).toSubring (π.val^j) ρ))
    (vis : Visible v A i ρ)

def jump (Q : ℕ) := (Q^3-1)/2 - (Q-1)/2

include p avg fin vis in
set_option maxHeartbeats 2400000 in
theorem orbit_quotient {x : V} (nz : x ≠ 0) (cancel : Cancels ρ x)
    (first : x ∈ fixedSpace (R).toSubring (π.val^1) ρ) :
    ∃ L : Submodule k V, Stable ρ L ∧
      ∀ j : ℕ, 0 < j →
        heights v ρ (orbit ρ x) π j = weight (Q₀) j 1 + heights v ρ L π j := by
  have : Group.IsPerfect (GroupSp I K) := Sp.perfect
  have : NeBot (𝓝[≠] (0 : I → K)) := Arithmetic.OddProduct.punctured i
  obtain ⟨z,T,eq,hit⟩ := vis x (not_fixed cancel nz)
  let M := fullModel A i z
  let B := orbit ρ x
  have st : Stable ρ B := orbit_stable ρ x
  have hx : x ∈ B := orbit_mem ρ x
  have ev : A.action i z M.J (A.ball I) = A.ball I := by
    apply Subtype.ext
    funext y
    exact (M.reflect _ y).trans ((A.indicator I).reflect y)
  have res : Respects ρ (A.action i z) B T := fun g y _ => eq g y
  have n : B.map T ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_,⟨x,hx,rfl⟩,hit⟩
  rcases select_quotient M st res n (A.ball I) ev (A.indicator I).one with
    ⟨l,r,im⟩ | ⟨l,r,im⟩
  · let d := -(Valued.v z.val).log
    have a : Valued.v z.val = WithZero.exp (-d) := by
      rw [show -d = (Valued.v z.val).log by simp [d],WithZero.exp_log (by simp)]
    have lne : l x ≠ 0 := by
      intro zero
      have sub : B ≤ l.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨g,rfl⟩
        exact LinearMap.mem_ker.mpr ((r g x hx).trans (by rw [zero,map_zero]))
      have e : B.map l = ⊥ := by
        apply eq_bot_iff.mpr
        rintro _ ⟨y,hy,rfl⟩
        exact LinearMap.mem_ker.mp (sub hy)
      rw [im] at e
      have pos := weight_positive (residue_bound v A i) d
      unfold weight at pos
      rw [← image_formula v A i p a (by decide),e,bot_inf_eq,finrank_bot] at pos
      exact lt_irrefl _ pos
    have mem : l x ∈ (B ⊓ fixedSpace (R).toSubring (π.val^1) ρ : Submodule k V).map l :=
      ⟨x,⟨hx,first⟩,rfl⟩
    have pos := fin 1 (by decide)
    have : FiniteDimensional k (B ⊓ fixedSpace (R).toSubring (π.val^1) ρ : Submodule k V) :=
      Submodule.finiteDimensional_of_le inf_le_right
    have high : 0 < finrank k ((B ⊓ fixedSpace (R).toSubring (π.val^1) ρ : Submodule k V).map l) :=
      Module.finrank_pos_iff.mpr ⟨⟨_,mem⟩,0,fun e => lne (congrArg Subtype.val e)⟩
    rw [Respects.image st r avg (by decide),im,image_formula v A i p a (by decide)] at high
    have odd : d % 2 = 1 := by
      by_contra bad
      simp [width,show d%2 = 0 by omega] at high
    refine ⟨_,Respects.kernel st r,fun j pos => ?_⟩
    have e := Respects.count st r avg pos (fin j pos)
    rw [im,image_formula v A i p a pos,show width j d = width j 1 by simp [width,odd]] at e
    exact e
  exact (no_line cancel l (fun g => r g x hx) im).elim

end
end ACSP.Sp.Parameter.Depth
