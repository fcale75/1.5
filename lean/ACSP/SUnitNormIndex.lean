import ACSP.NormRay
import ACSP.SUnitSquareOrder
import ACSP.RayPrescription

/-! # Counting local conditions on the idele class group

After enlarging S to generate the ideal class group, every idele class
has a representative integral and invertible outside S. Two such
representatives differ by an S-unit.
-/
namespace ACSP.FiniteIdeles.LocalIndex
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses
open scoped NumberField.AdeleRing Classical
variable {E : Type} [Field E] [NumberField E]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "Ad" => 𝔸ᶠ[E]ˣ
variable (S : Finset (HeightOneSpectrum (𝓞 E)))

def restricted : Subgroup Ad where
  carrier := {x | ∀ v ∉ S, val v x = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := fun hx hy v hv => by rw [map_mul,hx v hv,hy v hv,one_mul]
  inv_mem' := fun hx v hv => by rw [map_inv,hx v hv,inv_one]

theorem principal_iff (a : Eˣ) :
    (data E).δ a ∈ restricted S ↔ a ∈ sUnits (S : Set Pl) := by
  change (∀ v ∉ S, val v ((data E).δ a) = 1) ↔ ∀ v ∉ S, v.valuationOfNeZero a = 1
  simp only [show ∀ v : Pl, val v ((data E).δ a) = v.valuationOfNeZero a from
    fun v => agrees v a]

def diagonal : sUnits (S : Set Pl) →* restricted S :=
  ((data E).δ.comp (sUnits (S : Set Pl)).subtype).codRestrict _ fun a =>
    (principal_iff S _).mpr a.property

theorem decompose (pr : PrincipalAway (S : Set Pl)) (x : Ad) :
    ∃ a : Eˣ, x / (data E).δ a ∈ restricted S := by
  obtain ⟨a,ha⟩ := QuadraticForms.principal_adjust pr x
  exact ⟨a,fun v hv => by rw [map_div,ha v hv,div_self']⟩

variable (N : ∀ v : ↥S, Subgroup (v.val.adicCompletion E)ˣ)

def project : restricted S →* ∀ v : ↥S, (v.val.adicCompletion E)ˣ ⧸ N v :=
  MonoidHom.pi fun v => (QuotientGroup.mk' (N v)).comp
    ((component v.val).comp (restricted S).subtype)

theorem project_onto : Function.Surjective (project S N) := by
  intro y
  choose z hz using fun v => QuotientGroup.mk'_surjective (N v) (y v)
  let x : ∀ v : Pl, (v.adicCompletion E)ˣ := fun v => if h : v ∈ S then z ⟨v,h⟩ else 1
  refine ⟨⟨prescribe S x,fun v => prescribe_outside S x v⟩,?_⟩
  funext v
  change QuotientGroup.mk' (N v) (component v.val (prescribe S x)) = y v
  rw [prescribe_inside S x _ v.property,show x v.val = z v by simp [x,v.property]]
  exact hz v

private theorem count_ker {G : Type*} [Group G] {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, CommGroup (A i)] (U : ∀ i, Subgroup (A i))
    (f : G →* ∀ i, A i ⧸ U i) (onto : Function.Surjective f) :
    f.ker.index = ∏ i, (U i).index := by
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr onto,
    Nat.card_congr (Subgroup.topEquiv).toEquiv,Nat.card_pi]
  rfl

theorem local_product : (project S N).ker.index = ∏ v : ↥S, (N v).index :=
  count_ker N (project S N) (project_onto S N)

def level : Subgroup Ad :=
  (data E).δ.range ⊔ (project S N).ker.map (restricted S).subtype

theorem restrict_level :
    (level S N).comap (restricted S).subtype =
      (project S N).ker ⊔ (diagonal S).range := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro x hx
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,hb,rfl⟩,e⟩ := Subgroup.mem_sup.mp
      (show x.val ∈ level S N from hx)
    change (data E).δ a * b.val = x.val at e
    have mem : (data E).δ a ∈ restricted S :=
      (restricted S).mul_mem_cancel_right b.property |>.mp (by rw [e]; exact x.property)
    refine Subgroup.mem_sup.mpr ⟨b,hb,_,⟨⟨a,(principal_iff S _).mp mem⟩,rfl⟩,?_⟩
    exact Subtype.ext ((mul_comm b.val _).trans e)
  · exact fun x hx => (le_sup_right : _ ≤ level S N) ⟨x,hx,rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact (le_sup_left : _ ≤ level S N) ⟨a.val,rfl⟩

theorem product_formula (pr : PrincipalAway (S : Set Pl)) :
    ((project S N).ker.comap (diagonal S)).index * (level S N).index =
      ∏ v : ↥S, (N v).index := by
  have all : level S N ⊔ restricted S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := decompose S pr x
    exact Subgroup.mem_sup.mpr
      ⟨_,(le_sup_left : _ ≤ level S N) ⟨a,rfl⟩,_,ha,mul_div_cancel _ _⟩
  have eq : ((level S N).comap (restricted S).subtype).index = (level S N).index := by
    rw [Subgroup.index_comap,Subgroup.range_subtype,← Subgroup.relIndex_sup_left,all,
      Subgroup.relIndex_top_right]
  rw [← local_product,← eq,restrict_level,Subgroup.index_comap,
    ← Subgroup.relIndex_sup_left,Subgroup.relIndex_mul_index le_sup_left]

end
end ACSP.FiniteIdeles.LocalIndex
