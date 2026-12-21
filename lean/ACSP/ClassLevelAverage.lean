import ACSP.CompactIntegral
import ACSP.ClassSubquotient
import ACSP.ClassMassLevel

/-! # Returning a translate to the original level

Averaging the translate by a over U gives the operator of UaU divided by
its degree. It suffices to average the values at the chosen representatives.
-/
namespace ACSP.ClassSet
open Weil Picard DoubleCoset
noncomputable section
variable {A K : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] {Γ : Subgroup A} {U : OpenSubgroup A}
    (I : Wild.Average U.toSubgroup K)
local notation "R" => regular A K
local notation "P" => pullClass Γ U.toSubgroup K
local notation "C" => Classes Γ U.toSubgroup

def levelAverage (Γ : Subgroup A) (I : Wild.Average U.toSubgroup K) :
    (A → K) →ₗ[K] (Classes Γ U.toSubgroup → K) where
  toFun f c := I.integral (fun u => f (c.out * u.val))
  map_add' f g := funext fun c => I.integral.map_add
    (fun u => f (c.out * u.val)) (fun u => g (c.out * u.val))
  map_smul' a f := funext fun c => I.integral.map_smul a (fun u => f (c.out * u.val))

omit [IsTopologicalGroup A] in
theorem levelAverage_pull (f : C → K) : levelAverage Γ I (P f) = f := by
  funext c
  have eq : (fun u : U.toSubgroup => P f (c.out*u.val)) = f c • (1 : U.toSubgroup → K) := by
    funext u
    have h := congrFun (pull_fixed f u.val u.property) c.out
    change P f (c.out*u.val) = P f c.out at h
    rw [h,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact congrArg f (out_eq' c)
  change I.integral _ = _
  rw [eq,map_smul,I.one,smul_eq_mul,mul_one]

theorem levelAverage_translate (f : C → K) (cp : IsCompact (U : Set A)) (a : A) :
    let q := wholePlace U cp a
    (q.S.card : K) • levelAverage Γ I (R a (P f)) = hecke K Γ U.toSubgroup q.S f := by
  intro q
  have lc := smooth_cyclic (f := f) U.isOpen _ (generator (R) (P f)).property
  have same (d : A) (hd : d ∈ q.S) :
      levelAverage Γ I (R d (P f)) = levelAverage Γ I (R a (P f)) := by
    obtain ⟨u,hu,v,hv,e⟩ := mem_doubleCoset.mp (q.inside d hd)
    change d = u*a*v at e
    rw [e,map_mul,LinearEquiv.mul_apply,pull_fixed f v hv]
    funext c
    let t : U.toSubgroup → K := fun b => P f (c.out * b.val * a)
    have ht : IsLocallyConstant t := by
      have h := (lc.comp_continuous (continuous_subtype_val.mul continuous_const :
        Continuous (fun b : U.toSubgroup => b.val*a))).comp (fun x => x c.out)
      change IsLocallyConstant (fun b : U.toSubgroup => P f (c.out*(b.val*a))) at h
      simpa only [t,mul_assoc] using h
    change I.integral (fun b => P f (c.out * b.val * (u*a))) = I.integral t
    rw [← I.right t ht ⟨u,hu⟩]
    congr 1
    funext b
    simp only [t,Subgroup.coe_mul,mul_assoc]
  have eq : ∑ d ∈ q.S, R d (P f) = P (hecke K Γ U.toSubgroup q.S f) := by
    funext b
    rw [Finset.sum_apply]
    exact (hecke_apply q.representatives f b).symm
  rw [← levelAverage_pull I (hecke K Γ U.toSubgroup q.S f),← eq,map_sum,
    Finset.sum_congr rfl same,Finset.sum_const,Nat.cast_smul_eq_nsmul]

end
end ACSP.ClassSet
