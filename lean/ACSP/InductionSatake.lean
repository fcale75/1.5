import ACSP.GaloisOnFactors
import ACSP.SatakeInChart

/-! # Reading the Satake polynomial on a single normalized local tensor factor -/
namespace ACSP.ClassSet
open Weil Detection Picard
open scoped TensorProduct
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K] [TopologicalSpace A]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    {v : Factor G A} {π : A →* X ≃ₗ[K] X} {τ : G →* E ≃ₗ[K] E}

theorem IsTensorFactor.summand (h : IsTensorFactor v π τ) :
    ∃ (i : E →ₗ[K] X) (p : X →ₗ[K] E), Function.LeftInverse p i ∧
      (∀ g y, π (v.incl g) (i y) = i (τ g y)) ∧ ∀ g x, p (π (v.incl g) x) = τ g (p x) := by
  obtain ⟨Y,ay,my,nt,η,_,_,_,e,act⟩ := h
  obtain ⟨z,nz⟩ := exists_ne (0:Y)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K nz
  let i := e.toLinearMap.comp (TensorProduct.mk K Y E z)
  let p := (TensorProduct.lid K E).toLinearMap.comp
    ((TensorProduct.map l (LinearMap.id : E →ₗ[K] E)).comp e.symm.toLinearMap)
  have ev (a : Y) (y : E) : p (e (a ⊗ₜ[K] y)) = l a • y := by
    simp only [p,LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply,
      TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lid_tmul]
  have localAct (g : G) (a : Y) (y : E) :
      π (v.incl g) (e (a ⊗ₜ[K] y)) = e (a ⊗ₜ[K] τ g y) := by
    have one : awayPart v (v.incl g) = 1 := by
      apply Subtype.ext
      change v.incl g * (v.incl (v.proj (v.incl g)))⁻¹ = 1
      rw [v.left,mul_inv_cancel]
    rw [act,v.left,one,map_one]
    rfl
  refine ⟨i,p,fun y => ?_,fun g y => localAct g z y,?_⟩
  · change p (e (z ⊗ₜ[K] y)) = y
    rw [ev,hl,one_smul]
  intro g x
  obtain ⟨t,rfl⟩ := e.surjective x
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,map_add,ha,hb]
  | tmul a b => rw [localAct,ev,ev,map_smul]

end
end ACSP.ClassSet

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
variable (P : Points B N)
local notation "G" => P.diagonal.range


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}



variable {Y : Type} [AddCommGroup Y] [Module K₂ Y] [Nontrivial Y]
    {τ : L.G v →* Y ≃ₗ[K₂] Y} {M : Standard L v (N.n v)}
    {s : K₂ˣ} {χ ξ : (v.adicCompletion F)ˣ →* K₂ˣ}

theorem UnramifiedInduction.globalTest (ind : UnramifiedInduction (N := N) M τ s χ ξ)
    (fac : IsTensorFactor (L.factor v) σ τ) :
    ∃ T : BorelTest (Norms.embedGL (N := N) M) σ,
      T.α = halfAbsolute v s * χ ∧ T.β = (halfAbsolute v s)⁻¹ * ξ := by
  obtain ⟨_,f,inj,act,upper⟩ := ind
  obtain ⟨i,p,left,_,proj⟩ := fac.summand
  let l : X →ₗ[K₂] K₂ := (LinearMap.proj 1).comp (f.comp p)
  have nz : l ≠ 0 := by
    intro zero
    obtain ⟨y,ny⟩ := exists_ne (0:Y)
    apply ny
    apply inj
    rw [map_zero]
    funext g
    have e : f (p (i (τ (M.chart g) y))) 1 = 0 := DFunLike.congr_fun zero _
    rw [left _,act,one_mul] at e
    exact e
  refine ⟨⟨l,nz,halfAbsolute v s * χ,(halfAbsolute v s)⁻¹ * ξ,?_⟩,rfl,rfl⟩
  intro g a b z ha hb x
  change f (p (σ ((L.factor v).incl (M.chart g)) x)) 1 = _ * f (p x) 1
  rw [proj,act,one_mul]
  simpa only [mul_one,MonoidHom.mul_apply,MonoidHom.inv_apply] using upper g a b z ha hb (p x) 1

theorem unramified_value {χ : (v.adicCompletion F)ˣ →* K₂ˣ}
    (triv : ∀ u, Valued.v (u : (v.adicCompletion F)ˣ).val = 1 → χ u = 1)
    {a b : (v.adicCompletion F)ˣ} (eq : Valued.v a.val = Valued.v b.val) : χ a = χ b := by
  have unit : Valued.v (a*b⁻¹).val = 1 := by
    rw [Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀,eq,
      mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr b.ne_zero)]
  have e := triv _ unit
  rwa [map_mul,map_inv,mul_inv_eq_one] at e

theorem UnramifiedInduction.polynomial (ind : UnramifiedInduction (N := N) M τ s χ ξ)
    (fac : IsTensorFactor (L.factor v) σ τ)
    (sq : s.val ^ 2 = (v.asIdeal.absNorm : K₂))
    (a : (v.adicCompletion F)ˣ) (ha : Valued.v a.val = WithZero.exp (-1 : ℤ)) :
    IsSatakePolynomial (N := N) M σ
      ((Polynomial.X - Polynomial.C (s.val * (χ a).val)) *
        (Polynomial.X - Polynomial.C (s.val * (ξ a).val))) := by
  obtain ⟨T,hα,hβ⟩ := ind.globalTest fac
  let b := (Standard.exists_uniformizer v (F := F)).choose
  have hb : Valued.v b.val = WithZero.exp (-1 : ℤ) := (Standard.exists_uniformizer v (F := F)).choose_spec
  have half : halfAbsolute v s b = s⁻¹ := by simp [halfAbsolute,hb]
  have c := unramified_value (χ := χ) (fun u h => (ind.1 u h).1) (ha.trans hb.symm)
  have e := unramified_value (χ := ξ) (fun u h => (ind.1 u h).2) (ha.trans hb.symm)
  refine ⟨T,?_⟩
  dsimp only
  rw [hα,hβ,c,e,MonoidHom.mul_apply,MonoidHom.mul_apply,MonoidHom.inv_apply,half,inv_inv,
    Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val,← sq,pow_two,← mul_assoc,
    mul_assoc s.val s.val,mul_inv_cancel₀ s.ne_zero,mul_one]

end
end ACSP.LocalGroups
