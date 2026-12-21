import ACSP.NormalizedSphericalExistence
import ACSP.TensorFactorRigidity
import ACSP.PlaceTensorExistence

/-! # The arithmetic Satake polynomial of an irreducible constituent

At a split spherical place the normalized polynomial exists, and is
independent of the local tensor factor, its realization in an induced
representation, the square root, matrix coordinates and uniformizer. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero



open Arithmetic WithZero ClassSet.Neighbor SplitCoordinates IsLocalRing
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "κ" => ResidueField (v.adicCompletionIntegers F)
local notation "G₂" => GL (Fin 2) (K)
local notation "Δ" => GeneralLinearGroup.det



variable {X : Type} [AddCommGroup X] [Module ℂ X] {σ : L.H →* X ≃ₗ[ℂ] X}

def NormalizedSatake (N : Norms (F := F) L) (σ : L.H →* X ≃ₗ[ℂ] X)
    (v : Pl) (P : Polynomial ℂ) : Prop :=
  ∃ (M : Standard L v (N.n v)) (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y)
    (τ : L.G v →* Y ≃ₗ[ℂ] Y), (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) ∧
    (∃ x ∈ fixedSpace τ (L.K v).toSubgroup, x ≠ 0) ∧
    IsTensorFactor (L.factor v) σ τ ∧
    ∃ (s : ℂˣ) (χ ξ : (v.adicCompletion F)ˣ →* ℂˣ),
      s.val ^ 2 = (v.asIdeal.absNorm : ℂ) ∧ ComplexInduction (N := N) M τ s χ ξ ∧
      ∃ a : (v.adicCompletion F)ˣ, Valued.v a.val = WithZero.exp (-1 : ℤ) ∧
        P =
          (Polynomial.X - Polynomial.C (s.val * (χ a).val)) *
          (Polynomial.X - Polynomial.C (s.val * (ξ a).val))

variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

set_option maxHeartbeats 2300000 in
theorem NormalizedSatake.exists_of_fixed (sm : Smooth σ) (ad : Admissible σ)
    (irr : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤)
    (M : Standard L v (Z.norms.n v))
    {x : X} (nx : x ≠ 0) (fx : ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x) :
    ∃ P, NormalizedSatake Z.norms σ v P := by
  let box : L.Box := ⟨L.K,fun i => isCompact_iff_compactSpace.mpr (L.compact i),
    Eventually.of_forall (fun _ => rfl)⟩
  have : LocallyCompactSpace L.H := box.level_compact.locallyCompactSpace_of_mem_nhds_of_group
    (box.level.isOpen.mem_nhds box.level.one_mem)
  have hx : x ∈ fixedSpace (σ.comp (L.factor v).incl) (L.K v).toSubgroup := fx
  obtain ⟨Y,nt,τ,sn,adm,ir,ex,cover,factor⟩ := smooth_tensor_factor (L.factor v) σ
    (L.inclusion v) sm irr (U := L.K v) (isCompact_iff_compactSpace.mpr (L.compact v))
    hx nx (L.projection v) ad
  obtain ⟨a,e⟩ := IsAlgClosed.exists_pow_nat_eq (v.asIdeal.absNorm : ℂ) (by decide : 0 < 2)
  have nz : (v.asIdeal.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  let s := Units.mk0 a (fun h => nz (e.symm.trans (by rw [h,zero_pow (by decide : 2 ≠ 0)])))
  obtain ⟨χ,ξ,ind⟩ := M.normalized_induction sn adm ir ex s
  obtain ⟨π,hπ⟩ := Standard.exists_uniformizer v (F := F)
  exact ⟨_,M,↥Y,inferInstance,inferInstance,τ,ir,ex,factor,s,χ,ξ,e,ind,π,hπ,rfl⟩

set_option maxHeartbeats 2000000 in
include J in
theorem NormalizedSatake.unique (odd : AwayFromTwo v)
    (ir : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) {P Q : Polynomial ℂ}
    (h : NormalizedSatake Z.norms σ v P) (k : NormalizedSatake Z.norms σ v Q) : P = Q := by
  obtain ⟨M,Y,add,modY,τ,it,⟨y,_,ny⟩,fac,s,χ,ξ,sq,ind,π,hπ,pol⟩ := h
  obtain ⟨M',Y',add',modY',υ,iu,⟨x,hx,nx⟩,fac',s',χ',ξ',sq',ind',a,ha,pol'⟩ := k
  have : Nontrivial Y := ⟨y,0,ny⟩
  have : Nontrivial Y' := ⟨x,0,nx⟩
  obtain ⟨T',hα',hβ'⟩ := ComplexInduction.roots (N := Z.norms) M' ind' sq' a ha
  obtain ⟨T,hα,hβ⟩ := ComplexInduction.roots (N := Z.norms) M ind sq π hπ
  obtain ⟨e,he⟩ := fac'.equivalent fac ir iu it
  have nz : T.f.comp e.toLinearMap ≠ 0 := by
    intro zero
    apply T.nz
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact DFunLike.congr_fun zero z
  let U : BorelTest M.chart.toMonoidHom υ :=
    ⟨T.f.comp e.toLinearMap,nz,T.α,T.β,by
      intro g a b z ha hb y
      change T.f (e (υ (M.chart g) y)) = _
      rw [he]
      exact T.upper g a b z ha hb (e y)⟩
  rw [pol,pol',← hα,← hβ,← hα',← hβ']
  exact M.same_polynomial π hπ M' U T' iu J odd nx hx a ha

set_option maxHeartbeats 2000000 in
include J in
theorem NormalizedSatake.existsUnique_iff (odd : AwayFromTwo v)
    (sm : Smooth σ) (ad : Admissible σ) (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤) :
    (∃! P, NormalizedSatake Z.norms σ v P) ↔
      Nonempty (Standard L v (Z.norms.n v)) ∧
      ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x := by
  constructor
  · rintro ⟨P,⟨M,Y,add,modY,τ,_,⟨x,hx,nx⟩,fac,_⟩,_⟩
    obtain ⟨i,_,left,act,_⟩ := fac.summand
    exact ⟨⟨M⟩,i x,fun z => nx (left.injective (z.trans (map_zero i).symm)),
      fun g hg => (act g x).trans (congrArg i (hx g hg))⟩
  rintro ⟨⟨M⟩,x,nx,hx⟩
  obtain ⟨P,hP⟩ := NormalizedSatake.exists_of_fixed sm ad ir M nx hx
  exact ⟨P,hP,fun _ hQ => NormalizedSatake.unique J odd ir hQ hP⟩

set_option maxHeartbeats 2200000 in
include J in
theorem NormalizedSatake.frobenius {W : Submodule ℂ (L.H → ℂ)}
    (c : ComplexConstituent J.points.diagonal.range W)
    (sm : Smooth (Shear.restrict (regular L.H ℂ) W c.stable))
    (ad : Admissible (Shear.restrict (regular L.H ℂ) W c.stable))
    {e : K₂ ≃+* ℂ} {ρ : Galois F →* GL (Fin 2) K₂} (odd : AwayFromTwo v)
    (matchAt : ∀ P, NormalizedSatake Z.norms (Shear.restrict (regular L.H ℂ) W c.stable) v P →
      (R).inertia v ≤ ρ.ker ∧ (ρ ((R).frob v)).val.charpoly.map e.toRingHom = P) :
    SphericalFrobenius Z.norms e W ρ v := by
  rintro std ⟨f,mem,nf,fix⟩
  let x : W := ⟨f,mem⟩
  obtain ⟨P,hP,_⟩ := (NormalizedSatake.existsUnique_iff J odd sm ad
    (restrict_simple c.stable c.simple)).mpr
      ⟨std,x,fun h => nf (congrArg Subtype.val h),fun g hg => Subtype.ext (funext (fix g hg))⟩
  obtain ⟨ur,eq⟩ := matchAt P hP
  obtain ⟨M,Y,add,modY,τ,ir,ex,fac,s,χ,ξ,sq,ind,π,hπ,pol⟩ := hP
  obtain ⟨i,_,left,act,_⟩ := fac.summand
  exact ⟨ur,M,Y,add,modY,τ,ir,ex,⟨i,left.injective,
    fun g y => congrFun (congrArg Subtype.val (act g y).symm)⟩,s,χ,ξ,sq,ind,π,hπ,eq.trans pol⟩

end
end ACSP.LocalGroups
