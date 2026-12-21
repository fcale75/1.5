import ACSP.IdeleSigns
import ACSP.ParityReduction

/-!
# Adjoining all finite signs before taking a simple submodule

The abstract direct product acts through multiplication. The overlap
between the two factors is harmless, since only their image acts.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

variable (J : LocalAlgebras B P)

theorem scalar_square (a : 𝔸ᶠ[F]ˣ) : P.norms.ν (J.points.scalar a) = a^2 := by
  apply (coordinates F).injective
  apply RestrictedProduct.ext
  intro w
  rw [coordinates_apply,coordinates_apply,map_pow,P.norms.at_place]
  change P.norms.n w (J.scalar w (component w a)) = _
  apply Units.ext
  apply (algebraMap (w.adicCompletion F) (B.completed w)).injective
  rw [J.norm,J.scalar_apply,Units.val_pow_eq_pow_val]
  let u := (component w a).val
  let ι := algebraMap (w.adicCompletion F) (B.completed w)
  change ι u * star (ι u) = ι (u^2)
  rw [(B.localModel (algebraMap F (w.adicCompletion F))).star_scalar,map_pow,sq]

def signInclusion : signGroup F →* P.norms.ν.ker :=
  (J.points.scalar.comp (signGroup F).subtype).codRestrict _ fun z => by
    change P.norms.ν (J.points.scalar z.val) = 1
    rw [scalar_square,sign_square]

theorem sign_central (a : P.norms.ν.ker) (z : signGroup F) :
    Commute a (signInclusion J z) :=
  Subtype.ext (Subgroup.mem_center_iff.mp (J.points.central ⟨z.val,rfl⟩) a.val)

theorem sign_fixed (β : Dˣ) (z : signGroup F) :
    twistBy J β (signInclusion J z) = signInclusion J z := by
  apply Subtype.ext
  change J.points.diagonal β * J.points.scalar z.val * (J.points.diagonal β)⁻¹ = _
  have e := Subgroup.mem_center_iff.mp (J.points.central ⟨z.val,rfl⟩) (J.points.diagonal β)
  rw [e,mul_inv_cancel_right]
  rfl

namespace ReductionAtTwo
variable (R : ReductionAtTwo B r)

def withSigns : R.K × signGroup F →* P.norms.ν.ker where
  toFun x := R.incl J x.1 * signInclusion J x.2
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [mul_assoc,mul_assoc,← mul_assoc (R.incl J b.1),(sign_central J _ a.2).eq,mul_assoc]

theorem withSigns_continuous : Continuous (R.withSigns J) := by
  have c : Continuous (signInclusion J) :=
    (J.points.scalar_continuous.comp continuous_subtype_val).subtype_mk _
  exact ((R.continuous J).comp continuous_fst).mul (c.comp continuous_snd)

def reduceFirst : R.K × signGroup F →* R.E :=
  R.p.comp (MonoidHom.fst _ _)

theorem reduce_onto : Function.Surjective R.reduceFirst := by
  intro x
  obtain ⟨g,rfl⟩ := R.onto x
  exact ⟨(g,1),rfl⟩

theorem reduce_lim (x : R.K × signGroup F) (hx : x ∈ R.reduceFirst.ker) :
    Tendsto (fun n : ℕ => x ^ (2^n : ℕ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => x.2 ^ (2^n : ℕ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ',pow_mul,show x.2 ^ 2 = 1 from Subtype.ext (sign_square x.2),one_pow]
  exact (R.lim x.1 hx).prodMk_nhds h

theorem commutes {a : P.norms.ν.ker} (h : ∀ k, Commute a (R.incl J k))
    (x : R.K × signGroup F) : Commute a (R.withSigns J x) :=
  (h x.1).mul_right (sign_central J a x.2)

end ReductionAtTwo

end FiniteIsometries
end
end ACSP.Arithmetic

