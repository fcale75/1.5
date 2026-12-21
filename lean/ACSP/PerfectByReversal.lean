import ACSP.TurnExponent
import ACSP.IndefiniteStrong

/-!
# Rational perfectness under the congruence theorem with a place inverted

The isotropic case follows from generation by transvections. In the
anisotropic case every character to ℚ/ℤ takes values in the subgroup
killed by four. Strong approximation and the congruence theorem after
inverting each finite place kill finite quotients.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField Characters
noncomputable section

theorem torsion_character {R : Type} [Group R] (f : R →* Multiplicative Tor)
    (four : ∀ x, f x ^ 4 = 1) : Finite f.range := by
  let T := {a : Tor | (4 : ℕ) • a = 0}
  have : Finite T := (AddCircle.finite_torsion (1 : ℚ) (by decide : 0 < 4)).to_subtype
  let j : f.range → T := fun y => ⟨y.val.toAdd,by
    obtain ⟨y,x,rfl⟩ := y
    change (4 : ℕ) • (f x).toAdd = 0
    rw [← toAdd_pow,four]; rfl⟩
  exact Finite.of_injective j (fun x y eq =>
    Subtype.ext (Multiplicative.toAdd.injective (congrArg (fun z : T => z.val) eq)))

variable {ι R : Type} [Group R] {L : LocalGroups ι} {ρ : R →* L.H}

theorem perfect_of_fourth [Nonempty ι] (dense : DenseRange ρ) (csp : ∀ v, InvertedAt ρ v)
    (four : ∀ f : R →* Multiplicative Tor, ∀ x, f x ^ 4 = 1) : Group.IsPerfect R := by
  constructor
  rw [← Abelianization.ker_of]
  refine top_unique fun x _ => MonoidHom.mem_ker.mpr ?_
  by_contra ne
  have nonzero : Additive.ofMul (Abelianization.of x) ≠ 0 :=
    fun e => ne (Additive.ofMul.injective e)
  obtain ⟨χ,nz⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero nonzero
  let f := (AddMonoidHom.toMultiplicativeRight (χ : Additive (Abelianization R) →+ Tor)).comp
    Abelianization.of
  have := torsion_character f (four f)
  have zero := rational_finite_quotient dense csp f.rangeRestrict x
  exact nz (Multiplicative.ofAdd.injective (congrArg (fun z : f.range => z.val) zero))

namespace FiniteIsometries
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
  [Algebra F D] [CharZero D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}

theorem rational_perfect (hd : B.definite) (norms : PositiveNorms F)
    (size : 2 < Fintype.card I) {σ : F →+* ℝ} {i j : I}
    (neg : σ (d i).val < 0) (pos : 0 < σ (d j).val)
    (csp : ∀ v, InvertedAt (diagonal B d) v) : PerfectAndInverted (diagonal B d) := by
  refine ⟨?_,csp⟩
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases iso : ∃ z, (B.hermitian d).h z z = 0 ∧ z ≠ 0
  · exact (B.isometry_normal d (Isotropic.normal B d iso)).1
  have dense := (strong_indefinite (d := d) (i := i) (j := j) (norms.model hd σ) neg pos).dense
  obtain ⟨p,hp,_,⟨φ⟩⟩ := Auxiliary.large_embedding F 2
  have : Nonempty (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    ⟨Auxiliary.EmbeddingPrime.place φ.toRingHom⟩
  exact perfect_of_fourth dense csp (Reversal.exponent_four norms hd
    (d := d) (fun x nx eq => iso ⟨x,eq,nx⟩) size)

end FiniteIsometries
end
end ACSP.Arithmetic
