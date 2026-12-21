import ACSP.HeckePlace

/-! # Independence of Hecke sums and commutation at different places -/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {A R : Type} [Group A] [CommRing R] {Γ U : Subgroup A} {a : A}

theorem hecke_eq_of_representatives {S T : Finset A}
    (hs : ∀ d ∈ S, d ∈ doubleCoset a U U)
    (us : ∀ x ∈ doubleCoset a U U, ∃! y, y ∈ S ∧ y⁻¹*x ∈ U)
    (ht : ∀ d ∈ T, d ∈ doubleCoset a U U)
    (ut : ∀ x ∈ doubleCoset a U U, ∃! y, y ∈ T ∧ y⁻¹*x ∈ U) :
    hecke R Γ U S = hecke R Γ U T := by
  have s := Representatives.of_double_coset a hs us
  have t := Representatives.of_double_coset a ht ut
  have pick (x : S) : ∃ y : T, (y.val : A ⧸ U) = (x.val : A ⧸ U) := by
    obtain ⟨y,hy,h⟩ := (ut _ (hs _ x.property)).exists
    exact ⟨⟨y,hy⟩,QuotientGroup.eq.mpr h⟩
  choose p hp using pick
  have bij : Function.Bijective p := by
    constructor
    · intro x y eq
      exact Subtype.ext (s.distinct _ x.property _ y.property
        (QuotientGroup.eq.mp (by rw [← hp,← hp,eq])))
    intro y
    obtain ⟨x,hx,h⟩ := (us _ (ht _ y.property)).exists
    let z : S := ⟨x,hx⟩
    refine ⟨z,Subtype.ext (t.distinct _ (p z).property _ y.property ?_)⟩
    exact QuotientGroup.eq.mp ((hp z).trans (QuotientGroup.eq.mpr h))
  ext f c
  rw [← out_eq' c,hecke_apply s,hecke_apply t,← Finset.sum_coe_sort S,← Finset.sum_coe_sort T]
  apply Fintype.sum_equiv (Equiv.ofBijective p bij)
  intro x
  apply congrArg f
  apply DoubleCoset.eq.mpr
  refine ⟨1,Γ.one_mem,_,QuotientGroup.eq.mp (hp x).symm,?_⟩
  simp [mul_assoc]

namespace HeckePlace
variable [TopologicalSpace A] [IsTopologicalGroup A] (q r : HeckePlace U)

theorem local_support {d : A} (hd : d ∈ q.S) : ∃ x, d = q.v.incl x := by
  obtain ⟨u,rfl⟩ := q.support hd
  exact ⟨q.v.proj u * q.a,(map_mul _ _ _).symm⟩

theorem commute (apart : ∀ x, q.v.proj (r.v.incl x) = 1) :
    Commute (hecke R Γ U q.S) (hecke R Γ U r.S) := by
  apply LinearMap.ext
  intro f
  funext c
  change hecke R Γ U q.S (hecke R Γ U r.S f) c = hecke R Γ U r.S (hecke R Γ U q.S f) c
  rw [← out_eq' c,hecke_apply q.representatives,hecke_apply r.representatives]
  simp only [hecke_apply r.representatives,hecke_apply q.representatives]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨x,rfl⟩ := r.local_support hd
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [mul_assoc,q.away (apart x) hb,mul_assoc]

end HeckePlace
end
end ACSP.ClassSet
