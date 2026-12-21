import ACSP.AbelianDichotomy
import ACSP.CentralExtensionClass

/-! # Detecting a sign from a central extension of arbitrary order

The rational lift extends to the arithmetic completion because the
preimage of a compact open subgroup is compact. A character detecting
a central element in the closed commutator subgroup then gives a
nonzero invariant character of the congruence kernel.
-/
namespace ACSP.Arithmetic
open Kernel Topology
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G E : Type} [Group R] [Group G] [Group E]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TotallyDisconnectedSpace E]
    {ρ : R →* G} {q : E →* G} [CompactSpace q.ker]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [TotallyDisconnectedSpace E] in
theorem compact_over_image (V : OpenSubgroup E) (cv : IsCompact (V : Set E)) :
    IsCompact (q ⁻¹' (q '' (V : Set E))) := by
  have k : IsCompact (q.ker : Set E) := isCompact_iff_compactSpace.mpr inferInstance
  have eq : q ⁻¹' (q '' (V : Set E)) =
      (fun z : E × E => z.1*z.2) '' ((V : Set E) ×ˢ (q.ker : Set E)) := by
    ext x
    constructor
    · rintro ⟨v,hv,h⟩
      exact ⟨(v,v⁻¹*x),⟨hv,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,h,inv_mul_cancel])⟩,
        mul_inv_cancel_left _ _⟩
    rintro ⟨⟨v,a⟩,⟨hv,ha⟩,rfl⟩
    exact ⟨v,hv,by simp only [map_mul,MonoidHom.mem_ker.mp ha,mul_one]⟩
  rw [eq]
  exact (cv.prod k).image (continuous_fst.mul continuous_snd)

theorem invariant_from_extension (dense : DenseRange ρ) (cen : q.ker ≤ Subgroup.center E)
    (d : R →* E) (lift : ∀ r, q (d r) = ρ r)
    (ct : Continuous q) (op : IsOpenMap q) (sur : Function.Surjective q)
    (V : OpenSubgroup E) (cv : IsCompact (V : Set E))
    (x : q.ker) (ne : x.val ≠ 1) (der : x.val ∈ (commutator E).topologicalClosure)
    (U : OpenSubgroup G) (cp : IsCompact (U : Set G)) (pre : IsCompact (q ⁻¹' (U : Set G))) :
    ∃ f : circleCharacters (GroupOf ρ U) (p ρ U).ker, f.val ≠ 0 := by
  obtain ⟨F,cF,hF⟩ := extend_lattice ρ U cp d (U.toSubgroup.comap q) pre (by
    intro r
    change q (d r.val) ∈ U
    rw [lift]
    exact r.property)
  have eq : q ∘ F = p ρ U := by
    apply (rational_dense ρ (cosetAction ρ U)).equalizer (ct.comp cF) (projection_continuous _ _)
    funext r
    change q (F (j ρ U r)) = ρ r
    rw [hF,lift]
  obtain ⟨f,nf⟩ := detect_central cen x ne
  obtain ⟨b,hb⟩ := cocycle_of_character d lift ct op sur V.toSubgroup V.isOpen cv f
  obtain ⟨t,c,h,ht⟩ := hb
  obtain ⟨g,hg⟩ := character_of_splitting (p ρ U) b (t ∘ F) (c.comp cF) (by
    intro y z
    simp only [Function.comp_apply,map_mul,h]
    exact congrArg b.val (Prod.ext (congrFun eq y) (congrFun eq z)))
  refine ⟨g,fun zero => ?_⟩
  have hz : Transgressed (p ρ U) g (0 : splitCocycles ρ) :=
    ⟨0,continuous_const,by simp,fun z => (congrFun zero z).symm⟩
  obtain ⟨onto,o,_⟩ := properties ρ U cp dense
  have trivial := hg.unique (o.isQuotientMap (projection_continuous _ _) onto) hz
  have zeroE : Transgressed q ⟨0,zero_circle⟩ (0 : splitCocycles ρ) :=
    ⟨0,continuous_const,by simp,fun _ => rfl⟩
  obtain ⟨χ,hχ,res⟩ := Transgressed.fiber ct (f := f) (b := b) ⟨t,c,h,ht⟩ zeroE trivial
  have le : (commutator E).topologicalClosure ≤ χ.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χ)
      (isClosed_singleton.preimage hχ)
  have val : f.val x - 0 = (χ x.val).toAdd := res x
  rw [sub_zero,MonoidHom.mem_ker.mp (le der)] at val
  exact nf val

namespace FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField
variable {F D I : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [Fintype I] [DecidableEq I] [Nonempty I]
    (B : QuaternionModel F D) (d : I → Fˣ)
local notation "δ" => diagonal B d

theorem double_of_extension (dense : DenseRange δ)
    (rational : PerfectAndInverted δ)
    {q : E →* (groups B d).H} [CompactSpace q.ker] (cen : q.ker ≤ Subgroup.center E)
    (lift : (B.hermitian d).group →* E) (eq : ∀ r, q (lift r) = δ r)
    (ct : Continuous q) (op : IsOpenMap q) (sur : Function.Surjective q)
    (V : OpenSubgroup E) (cv : IsCompact (V : Set E))
    (x : q.ker) (ne : x.val ≠ 1) (der : x.val ∈ (commutator E).topologicalClosure) :
    HasDoubleClass δ := by
  let U : OpenSubgroup (groups B d).H := ⟨V.toSubgroup.map q,op _ V.isOpen⟩
  have cp : IsCompact (U : Set (groups B d).H) := cv.image ct
  have := second B d U cp
  have : Group.IsPerfect (B.hermitian d).group := rational.perfect
  apply double_class_of_two δ U cp dense
  refine ((Nat.dvd_prime Nat.prime_two).mp
    (invariant_bound B d U cp dense rational.inverted)).resolve_left ?_
  intro one
  rw [← Nat.card_coe_set_eq] at one
  obtain ⟨g,ng⟩ := invariant_from_extension dense cen lift eq ct op sur V cv x ne der U cp
    (compact_over_image V cv)
  exact ng (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp one).1.elim g ⟨0,zero_circle⟩))

end FiniteIsometries
end
end ACSP.Arithmetic
