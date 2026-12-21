import ACSP.StrongOutside
import ACSP.LocalAxisAction
import ACSP.CompletedQuaternion
import ACSP.CompactNormOne
import ACSP.DefiniteQuotient

/-!
# Strong approximation for the norm-one group of a definite quaternion algebra

On norm-one elements the inverse is conjugation. Thus weak approximation
in the four coordinates also gives approximation as units. A quaternion
is determined by its image in any one completion.
-/
namespace ACSP.Hermitian.FinitePlaces

theorem weak {F D : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} (V : FinitePlaces B) : WeakNormOne V.f :=
  weak_norm_one V.denseRange V.st B.comm B.nontriv (fun i => (V.localModel i).comm)
    (fun i => (V.localModel i).scalar)

end ACSP.Hermitian.FinitePlaces

namespace ACSP.Arithmetic.LocalAlgebras
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain ClassSet
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} (J : LocalAlgebras B P)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem local_neighborhood (v : Pl) (g : (P.norms.n v).ker) {U : Set (L.G v)}
    (near : U ∈ 𝓝 g.val) :
    ∃ W ∈ 𝓝 (J.unitaryAt v g).val, ∀ z : unitary (B.completed v),
      z.val ∈ W → (J.model v).symm (Unitary.toUnits z) ∈ U := by
  have c : Continuous (Unitary.toUnits (R := B.completed v)) :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val,continuous_star.comp continuous_subtype_val⟩
  let f := fun z : unitary (B.completed v) => (J.model v).symm (Unitary.toUnits z)
  have cont : Continuous f := (J.model v).symm.continuous.comp c
  have h : f ⁻¹' U ∈ 𝓝 (J.unitaryAt v g) := cont.continuousAt (by
    simpa [f,J.unitaryAt_units] using near)
  rw [nhds_subtype,mem_comap] at h
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,fun _ hz => e hz⟩

theorem weak_diagonal : P.norms.Weak J.points.normOne.range := by
  intro s fin y hy U near
  rcases s.eq_empty_or_nonempty with rfl|ne
  · exact ⟨1,Subgroup.one_mem _,by simp⟩
  let : Finite s := fin.to_subtype
  let : Nonempty s := ne.to_subtype
  let V := B.finitePlaces s
  let g (v : s) : (P.norms.n v.val).ker := ⟨y v.val,hy _ v.property⟩
  let u (v : s) : B.completed v.val := (J.unitaryAt v.val (g v)).val
  have eq : u * star u = 1 :=
    funext fun v => (Unitary.mem_iff.mp (J.unitaryAt v.val (g v)).property).2
  choose W hw go using fun v : s => J.local_neighborhood v.val (g v) (near _ v.property)
  have hW : Set.univ.pi W ∈ 𝓝 u := set_pi_mem_nhds (Set.toFinite _) (fun v _ => hw v)
  obtain ⟨a,ha,hit⟩ := V.weak u eq _ hW
  let z : unitary D := ⟨a,Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp ha,ha⟩⟩
  refine ⟨J.points.normOne z,⟨z,rfl⟩,fun v hv => ?_⟩
  let b := P.norms.coordinate v (J.points.normOne z)
  have val : (J.unitaryAt v b).val = V.f a ⟨v,hv⟩ :=
    congrArg Units.val (J.rational_apply v (Unitary.toUnits z))
  have e := go ⟨v,hv⟩ (J.unitaryAt v b) (val.symm ▸ hit ⟨v,hv⟩ (Set.mem_univ _))
  rw [J.unitaryAt_units,ContinuousMulEquiv.symm_apply_apply] at e
  exact e

theorem injective_diagonal (v : Pl) :
    Function.Injective ((P.norms.coordinate v).comp J.points.normOne.range.subtype) := by
  rintro ⟨_,u,rfl⟩ ⟨_,w,rfl⟩ e
  change P.norms.coordinate v (J.points.normOne u) =
    P.norms.coordinate v (J.points.normOne w) at e
  have eq := congrArg (fun z => (J.unitaryAt v z).val) e
  change (J.model v (J.rational v (Unitary.toUnits u))).val =
    (J.model v (J.rational v (Unitary.toUnits w))).val at eq
  rw [J.rational_apply,J.rational_apply] at eq
  have h : u = w :=
    Subtype.ext ((B.toLocal (algebraMap F (v.adicCompletion F))).injective eq)
  subst w
  rfl

theorem strong_away {K : Type} [NontriviallyNormedField K] (p : LocalGroups.Split P.norms K) :
    StrongAway (J.points.diagonal.comp Unitary.toUnits) (fun v => (P.norms.n v).ker) p.v := by
  let _ := FiniteIdeles.separated F
  have cc := CompactClasses.of_kernel (e := P.norms.ν.ker.subtype) IsEmbedding.subtypeVal
    (Subgroup.range_subtype _) P.norms.continuous _ J.compact_normOne
  exact p.strong_away J.points.normOne cc J.weak_diagonal P.ordinary J.injective_diagonal

end
end ACSP.Arithmetic.LocalAlgebras
