import ACSP.AdeleEntries
import ACSP.PlaneSurfaces
import ACSP.PrimesAbove
import ACSP.OmitPrime

/-!
# The entries after omitting the places over t

At a place over t the local isometry is the identity. At every
other place it is the original isometry. This agrees exactly
with using the central idempotent in the ring of finite adeles.
-/
namespace ACSP.Arithmetic.AmbientPlane.LocalActions
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} (Q : Y.LocalActions)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open Detection Auxiliary Picard.Sim
variable {t : ℕ} [Fact t.Prime] (s : SplitAt F t)
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) (hv : ∀ i, (v i).σ = i.toRingHom)
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "Λ" => Q.aboveSplit s v hv

theorem erased (g : M.H) (w : Pl) (hw : (t : 𝓞 F) ∈ w.asIdeal) :
    (Λ).family.bundle.outside g w = 1 := by
  have inj : Function.Injective (fun i : I => i.toRingHom) :=
    fun _ _ e => AlgHom.ext fun x => RingHom.congr_fun e x
  obtain ⟨i,e⟩ := EmbeddingPrime.cover _ inj s.count w hw
  rw [← hv] at e
  subst w
  let l := (Q.chart (v i)).place
  apply (map_eq_one_iff _ l.chart.symm.injective).mp
  exact congrFun (((Λ).family.bundle.remainder g).property :
    (Λ).family.bundle.proj ((Λ).family.bundle.outside g) = 1) i

theorem kept (g : M.H) (w : Pl) (hw : (t : 𝓞 F) ∉ w.asIdeal) :
    (Λ).family.bundle.outside g w = g w := by
  let D := (Λ).family
  have off (i : I) (a) : (M.factor w).proj ((D.place i).incl a) = 1 := by
    let l := (Q.chart (v i)).place
    have ne : w ≠ l.v := by
      intro e
      apply hw
      rw [e]
      exact EmbeddingPrime.over (v i).σ
    exact M.disjoint ne (l.chart a)
  have out (x) : (M.factor w).proj (D.product x) = 1 := by
    change (M.factor w).proj (Finset.univ.toList.map (fun i => (D.place i).incl (x i))).prod = _
    generalize (Finset.univ : Finset (I)).toList = l
    induction l with
    | nil => simp
    | cons i l ih => rw [List.map_cons,List.prod_cons,map_mul,off,ih,one_mul]
  change (M.factor w).proj (g * (D.product (D.bundle.proj g))⁻¹) = (M.factor w).proj g
  rw [map_mul,map_inv,out,inv_one,mul_one]

def awayValue (t : ℕ) (x y : F) : 𝔸ᶠ[F] :=
  Away.outside F t * algebraMap F 𝔸ᶠ[F] x +
    (1 - Away.outside F t) * algebraMap F 𝔸ᶠ[F] y

theorem entries_outside (std : Q.standard) (g : (B.hermitian d).group) (b : Bool) (i : Index) :
    Q.adelicEntries std ((Λ).family.bundle.outside (Y.diagonal g)) (b,i) =
      awayValue t (coefficients B d (oriented g b) i) (coefficients B d (oriented 1 b) i) := by
  apply FiniteAdeleRing.ext
  intro w
  let f := algebraMap F (w.adicCompletion F)
  change Q.entries w ((Λ).family.bundle.outside (Y.diagonal g) w) (b,i) =
    Away.outside F t w * f _ + (1 - Away.outside F t w) * f _
  by_cases hw : (t : 𝓞 F) ∈ w.asIdeal
  · rw [Q.erased s v hv _ w hw,Away.at_prime w hw,zero_mul,sub_zero,one_mul,zero_add,
      ← map_one (Y.loc w)]
    exact Q.entries_diagonal w 1 b i
  rw [Q.kept s v hv _ w hw,Away.at_other w hw,one_mul,sub_self,zero_mul,add_zero]
  exact Q.entries_diagonal w g b i

end
end ACSP.Arithmetic.AmbientPlane.LocalActions
