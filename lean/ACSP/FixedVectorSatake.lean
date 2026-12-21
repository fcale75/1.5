import ACSP.WildTraceInterpolation
import ACSP.IntegralModelReduction

/-! # Realizing the Satake trace on one fixed vector -/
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


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable {X : Type} [AddCommGroup X] [Module ℂ X] {σ : L.H →* X ≃ₗ[ℂ] X}
    {e : K₂ ≃+* ℂ} {ρ π : Galois F →* GL (Fin 2) K₂}



open Polynomial

set_option maxHeartbeats 2400000 in
include J in
theorem NormalizedSatake.on_fixed (sm : Smooth σ) (ad : Admissible σ)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤)
    (cv : IsCompact (V : Set L.H)) (q : Z.norms.primes V p p)
    {x : X} (nx : x ≠ 0) (fx : x ∈ fixedSpace σ V.toSubgroup)
    {P : Polynomial ℂ} (sat : NormalizedSatake Z.norms σ q.val P) :
    ∑ g ∈ (Norms.operator cv q).S, σ g x = (-P.coeff 1) • x := by
  let M := q.property.split.some
  let v := q.val
  let box : L.Box := ⟨L.K,fun i => isCompact_iff_compactSpace.mpr (L.compact i),
    Eventually.of_forall (fun _ => rfl)⟩
  have : LocallyCompactSpace L.H := box.level_compact.locallyCompactSpace_of_mem_nhds_of_group
    (box.level.isOpen.mem_nhds box.level.one_mem)
  have hx : x ∈ fixedSpace (σ.comp (L.factor v).incl) (L.K v).toSubgroup :=
    fun g hg => fx _ (q.property.full.incl g hg)
  obtain ⟨Y,nt,τ,sn,adm,it,ex,cover,fac⟩ := smooth_tensor_factor (L.factor v) σ
    (L.inclusion v) sm ir (U := L.K v) (isCompact_iff_compactSpace.mpr (L.compact v))
    hx nx (L.projection v) ad
  obtain ⟨a,ea⟩ := IsAlgClosed.exists_pow_nat_eq (v.asIdeal.absNorm : ℂ) (by decide : 0 < 2)
  have nz : (v.asIdeal.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  let s := Units.mk0 a (fun h => nz (ea.symm.trans (by rw [h,zero_pow (by decide : 2 ≠ 0)])))
  obtain ⟨χ,ξ,ind⟩ := M.normalized_induction sn adm it ex s
  let π := (Standard.exists_uniformizer v (F := F)).choose
  have hπ := (Standard.exists_uniformizer v (F := F)).choose_spec
  have pol : P = (Polynomial.X - C (s.val * (χ π).val)) *
      (Polynomial.X - C (s.val * (ξ π).val)) :=
    NormalizedSatake.unique J q.property.odd ir sat
      ⟨M,↥Y,inferInstance,inferInstance,τ,it,ex,fac,s,χ,ξ,ea,ind,π,hπ,rfl⟩
  obtain ⟨T,hα,hβ⟩ := ComplexInduction.roots (N := Z.norms) M ind ea π hπ
  obtain ⟨i,l,left,_,proj⟩ := fac.summand
  have nonzero : T.f.comp l ≠ 0 := by
    intro zero
    apply T.nz
    ext z
    have e := DFunLike.congr_fun zero (i z)
    simpa [left z] using e
  let B₀ : BorelTest (Norms.embedGL (N := Z.norms) M) σ :=
    ⟨T.f.comp l,nonzero,T.α,T.β,by
      intro g a b z ha hb y
      change T.f (l (σ ((L.factor v).incl (M.chart g)) y)) = _
      rw [proj]
      exact T.upper g a b z ha hb (l y)⟩
  rw [Norms.trace_at_good cv q B₀ ir fx,pol,← hα,← hβ]
  congr 1
  simp [sub_mul,mul_sub,coeff_sub,B₀,π,v]
  ring

end
end ACSP.LocalGroups
