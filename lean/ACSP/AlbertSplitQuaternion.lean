import ACSP.AlbertLocalSummand
import ACSP.AlbertLocalRotation

/-! # A split quaternion in the octonions over every finite completion

In doubling coordinates (a,b) with parameter c, the square of (0,x)
is c times the reduced norm of x. Take norm 1/c. This gives a pure
element of square one anticommuting with the first old generator. -/
namespace ACSP.Cayley.Double.Corner
open Hermitian Arithmetic NumberField IsDedekindDomain Module Entries
open scoped Matrix Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
variable {O : Type} [NormedEntries O] [NormedSpace (v.adicCompletion F) O] [StarRing O]
    [IsScalarTower (v.adicCompletion F) O O] [SMulCommClass (v.adicCompletion F) O O]
    [Nontrivial O] [FiniteDimensional (v.adicCompletion F) O]
    {d : (v.adicCompletion F)ˣ} {S : ScalarStar (v.adicCompletion F) O}
    (M : Composition (v.adicCompletion F) O) (dim : finrank (v.adicCompletion F) O = 8)
    (nd : M.Nondegenerate)

open Local
set_option maxHeartbeats 1600000
include dim nd in
theorem split_plane_exists : ∃ P : M.Pair, P.a = 1 ∧ P.b ≠ 0 := by
  obtain ⟨P,ha,hb⟩ := initial_plane v M dim nd
  obtain ⟨C,inc,nc⟩ := P.doubling dim nd ha hb
  obtain ⟨x,hx⟩ := local_lengths v C M P.model ha hb C.c⁻¹ (inv_ne_zero nc)
  have sq : Local.second C x * Local.second C x = 1 := by
    rw [Local.second_product,(P.model.comm x).eq.symm,map_smul,← C.incl_mul,← C.incl_star,
      M.norm_eq,hx,smul_smul,mul_inv_cancel₀ nc,one_smul]
  have a : -M.norm (Local.second C x) = 1 := by
    apply smul_left_injective K (one_ne_zero : (1:O) ≠ 0)
    dsimp only
    rw [← M.square (Local.second_conj C x),sq,one_smul]
  let i : ℍ[K,P.a,P.b] := ⟨0,1,0,0⟩
  have e : C.incl i = P.i := by
    rw [inc]
    change (0:K) • (1:O) + (1:K) • P.i + (0:K) • P.j + (0:K) • P.k = P.i
    simp
  have anti : P.i * Local.second C x = -(Local.second C x * P.i) := by
    have star_i : star i = -i := by ext <;> simp [i]
    rw [← e]
    apply C.pair.injective
    simp [C.mul,Local.pair_second,C.pair_incl,star_i]
  exact ⟨⟨Local.second C x,P.i,Local.second_conj C x,P.pure_i,anti⟩,a,ha⟩

end
end ACSP.Cayley.Double.Corner
