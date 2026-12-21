import ACSP.LevelLimit
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier

/-!
# The discrete groups at the open levels

Let d : Γ → E have dense image, where E is the profinite completion.
A homomorphism from a finite-index subgroup of Γ into an additive field
of positive characteristic has finite image if Γ is finitely generated.
It then extends uniquely to the corresponding open subgroup of E.
-/
namespace ACSP.Levels
open Kernel

variable {Γ E k : Type*} [Group Γ] [Group E] [TopologicalSpace E] [Field k]
    {d : Γ →* E} {U : Subgroup E}

def atLevel (d : Γ →* E) (U : Subgroup E) : U.comap d →* U :=
  (d.comp (U.comap d).subtype).codRestrict U fun x => x.property

theorem dense_atLevel (dense : DenseRange d) (op : IsOpen (U : Set E)) :
    DenseRange (atLevel d U) := by
  intro x
  rw [mem_closure_iff]
  intro S o h
  obtain ⟨a,y,hy,ha⟩ := dense.exists_mem_open (op.isOpenMap_subtype_val S o)
    ⟨x.val,x,h,rfl⟩
  have m : a ∈ U.comap d := by
    change d a ∈ U
    rw [← ha]
    exact y.property
  exact ⟨y,hy,⟨a,m⟩,Subtype.ext ha.symm⟩

/-- Restrict a continuous character to the dense discrete subgroup. -/
def discrete (d : Γ →* E) (U : Subgroup E) (k : Type*) [Field k] :
    V U k →ₗ[k] (Additive (U.comap d) →+ k) where
  toFun f := MonoidHom.toAdditiveLeft ((asHom f).comp (atLevel d U))
  map_add' := by intro f g; rfl
  map_smul' := by intro a f; rfl

theorem discrete_injective (dense : DenseRange d) (op : IsOpen (U : Set E)) :
    Function.Injective (discrete d U k) := by
  intro f g eq
  apply Subtype.ext
  funext x
  have lc := f.property.2.sub g.property.2
  apply sub_eq_zero.mp
  apply (dense_atLevel dense op).induction_on (p := fun t => (f.val - g.val) t = 0)
    x (lc.isClosed_fiber 0)
  intro a
  exact sub_eq_zero.mpr (DFunLike.congr_fun eq (Additive.ofMul a))

theorem finite_values [Group.FG Γ] (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ)
    (f : Γ →* Multiplicative k) : Finite f.range := by
  apply CommGroup.finite_of_fg_isMulTorsion
  intro a
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ,pos,Subtype.ext ?_⟩
  change a.val ^ ℓ = 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
  rfl

/-- The finite-index neighborhood property of profinite completion. -/
def Cofinal (d : Γ →* E) : Prop :=
  ∀ H : Subgroup Γ, H.FiniteIndex →
    ∃ N : OpenNormalSubgroup E, N.toOpenSubgroup.toSubgroup.comap d ≤ H

theorem atLevel_kernel [Group.FG Γ] [U.FiniteIndex]
    (cofinal : Cofinal d) (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ)
    (f : U.comap d →* Multiplicative k) :
    ∃ N : OpenNormalSubgroup E, ∀ x : U.comap d, d x.val ∈ N → f x = 1 := by
  have : Finite f.range := finite_values ℓ pos f
  let H := U.comap d
  have fin : (f.ker.map H.subtype).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨N,hn⟩ := cofinal _ fin
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨y,hy,eq⟩ := hn (show x.val ∈ N.toOpenSubgroup.toSubgroup.comap d from hx)
  exact MonoidHom.mem_ker.mp ((show y = x from Subtype.ext eq) ▸ hy)

variable [IsTopologicalGroup E] [CompactSpace E] [Group.FG Γ]

theorem discrete_surjective (dense : DenseRange d) (cofinal : Cofinal d)
    (op : IsOpen (U : Set E)) (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ) :
    Function.Surjective (discrete d U k) := by
  intro χ
  let f := AddMonoidHom.toMultiplicativeRight χ
  have : U.FiniteIndex := by
    have : Finite (E ⧸ U) := U.quotient_finite_of_isOpen op
    exact U.finiteIndex_of_finite_quotient
  obtain ⟨N,hN⟩ := atLevel_kernel cofinal ℓ pos f
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : DiscreteTopology (E ⧸ M) := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
  let π := (QuotientGroup.mk' M).comp U.subtype
  let r := π.comp (atLevel d U)
  have ker : r.rangeRestrict.ker ≤ f.ker := by
    intro a ha
    have eq : (QuotientGroup.mk' M) (d a.val) = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    exact hN a ((QuotientGroup.eq_one_iff _).mp eq)
  let φ := r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective ⟨f,ker⟩
  have base (a : U.comap d) : φ (r.rangeRestrict a) = f a :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_,ker⟩ _
  have cont : Continuous π := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have mem (x : U) : π x ∈ r.range := by
    obtain ⟨a,ha⟩ := (dense_atLevel dense op).exists_mem_open
      ((isOpen_discrete ({π x} : Set (E ⧸ M))).preimage cont) ⟨x,rfl⟩
    exact ⟨a,ha⟩
  let j := π.codRestrict r.range mem
  have cj : Continuous j := cont.subtype_mk mem
  let F : V U k := ⟨fun x => (φ (j x)).toAdd,fun x y => by
    simp only [map_mul,toAdd_mul],
    (IsLocallyConstant.of_discrete (fun z => (φ z).toAdd)).comp_continuous cj⟩
  refine ⟨F,?_⟩
  apply AddMonoidHom.ext
  intro x
  exact congrArg Multiplicative.toAdd (base x.toMul)

/-- Additive homomorphisms compute degree one with trivial coefficients. -/
noncomputable def discreteEquiv (dense : DenseRange d) (cofinal : Cofinal d)
    (op : IsOpen (U : Set E)) (ℓ : ℕ) [CharP k ℓ] (pos : 0 < ℓ) :
    V U k ≃ₗ[k] (Additive (U.comap d) →+ k) :=
  LinearEquiv.ofBijective (discrete d U k)
    ⟨discrete_injective dense op,discrete_surjective dense cofinal op ℓ pos⟩

end ACSP.Levels
