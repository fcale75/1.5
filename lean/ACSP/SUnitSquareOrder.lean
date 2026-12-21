import ACSP.PrincipalAway
import ACSP.DirichletSquareOrder
import ACSP.SquareOrderStep

/-! # The exact number of square classes of S-units -/
namespace ACSP.SquareClasses
noncomputable section

open NumberField FractionalIdeal IsDedekindDomain Filter
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Ideals" => (FractionalIdeal (𝓞 K)⁰ K)ˣ
local notation "P" => toPrincipalIdeal (𝓞 K) K

def sUnits (S : Set (HeightOneSpectrum (𝓞 K))) : Subgroup Kˣ where
  carrier := {x | ∀ v ∉ S, v.valuationOfNeZero x = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := fun hx hy v hv => by rw [map_mul,hx v hv,hy v hv,one_mul]
  inv_mem' := fun hx v hv => by rw [map_inv,hx v hv,inv_one]

theorem sUnits_iff (S : Set (HeightOneSpectrum (𝓞 K))) (x : Kˣ) :
    x ∈ sUnits S ↔ ∀ v ∉ S, ord v x = 0 :=
  forall_congr' fun _ => forall_congr' fun _ => (ord_eq _ _).symm

def emptyUnits : (𝓞 K)ˣ ≃* sUnits (K := K) ∅ := by
  let i := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have mem (x : (𝓞 K)ˣ) : i x ∈ sUnits (K := K) ∅ := by
    have h : ((P) (i x)).val = 1 := by
      rw [coe_toPrincipalIdeal]
      change spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x.val) = 1
      rw [← coeIdeal_span_singleton,Ideal.span_singleton_eq_top.mpr x.isUnit,← Ideal.one_eq_top]
      simp
    apply (sUnits_iff _ _).mpr
    intro v _
    have e := principal_count (i x) v
    rw [h,count_one] at e
    exact neg_eq_zero.mp e.symm
  refine MulEquiv.ofBijective (i.codRestrict _ mem) ⟨?_,?_⟩
  · intro x y h
    exact Units.map_injective (f := (algebraMap (𝓞 K) K).toMonoidHom)
      (IsFractionRing.injective (𝓞 K) K) (congrArg Subtype.val h)
  intro x
  have h (v : Pl) : v.valuationOfNeZero x.val = 1 := x.property v (Set.notMem_empty _)
  have one : (P) x.val = 1 := by
    apply Units.ext
    rw [Units.val_one,← finprod_heightOneSpectrum_factorization' K ((P) x.val).ne_zero]
    simp only [principal_count,h]
    simp
  obtain ⟨a,ha⟩ := principal_one x.val one
  exact ⟨a,Subtype.ext ha⟩

theorem sUnit_insert {S : Set (HeightOneSpectrum (𝓞 K))} {v : Pl} (out : v ∉ S) :
    modSquares (sUnits (insert v S)) = modSquares (sUnits S) * 2 := by
  let V := sUnits (insert v S)
  let f := v.valuationOfNeZero.comp V.subtype
  have nonzero : ∃ x, f x ≠ 1 := by
    obtain ⟨x,n,h⟩ := only_prime v
    have hx : x ∈ V := (sUnits_iff _ _).mpr fun w hw => h w (fun e => hw (Or.inl e))
    exact ⟨⟨x,hx⟩,mt (ord_eq v x).mpr n⟩
  have sub : sUnits S ≤ V := fun _ hx w hw => hx w (fun h => hw (Or.inr h))
  have ker : f.ker = (sUnits S).subgroupOf V := by
    apply le_antisymm
    · intro x hx w hw
      by_cases e : w = v
      · subst w
        exact hx
      exact x.property w (fun h => hw (h.resolve_left e))
    intro x hx
    exact (show x.val ∈ sUnits S from hx) v out
  rw [cyclic_step f nonzero,modSquares_congr ((MulEquiv.subgroupCongr ker).trans
    (Subgroup.subgroupOfEquivOfLe sub))]

theorem sUnit_order {S : Set (HeightOneSpectrum (𝓞 K))} (fin : S.Finite) :
    modSquares (sUnits S) = 2 ^ (Nat.card (InfinitePlace K) + S.ncard) := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    rw [← modSquares_congr (emptyUnits (K := K)),unit_square_order,Set.ncard_empty,add_zero]
  | insert out fin ih =>
    rw [sUnit_insert out,ih,Set.ncard_insert_of_notMem out fin,← add_assoc,pow_succ]

end
end ACSP.SquareClasses

