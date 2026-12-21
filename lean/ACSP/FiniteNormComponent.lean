import ACSP.LiftedComponents
import ACSP.CuspidalTransport
import ACSP.AdmissibleDensity
import ACSP.WildExtension
import ACSP.DefiniteAutomorphic

/-! # The finite-dimensional summands of a lifted class function -/
namespace ACSP.ClassSet
open Weil
noncomputable section
variable {A Z k X : Type} [Group A] [CommGroup Z] [Field k] [IsAlgClosed k]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X] [Nontrivial X]

theorem abelian_character (ν : A →* Z) (π : A →* X ≃ₗ[k] X)
    (irr : ∀ W, Stable π W → W ≠ ⊥ → W = ⊤) (ker : ν.ker ≤ π.ker) :
    ∃ χ : Z →* kˣ, ∀ g x, π g x = (χ (ν g)).val • x := by
  obtain ⟨x,nx⟩ := exists_ne (0 : X)
  have fixed : ∃ y ∈ fixedSpace π ⊥, y ≠ 0 := by
    refine ⟨x,?_,nx⟩
    intro g hg
    rw [Subgroup.mem_bot.mp hg,map_one]; rfl
  have comm (a b : A) : π a * π b = π b * π a := by
    rw [← map_mul,← map_mul,← inv_mul_eq_one,← map_inv,← map_mul]
    apply MonoidHom.mem_ker.mp
    apply ker
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_comm (ν a),inv_mul_cancel]
  have scalar (a : A) : ∃ c : kˣ, ∀ y, π a y = c.val • y := by
    obtain ⟨c,h⟩ := local_schur π irr fixed (π a).toLinearMap
      (fun b y => DFunLike.congr_fun (comm b a) y)
    have nz : c ≠ 0 := by
      intro z
      apply nx
      apply (π a).injective
      exact (h x).trans (by rw [z,zero_smul,map_zero])
    exact ⟨Units.mk0 c nz,h⟩
  choose c law using scalar
  let χ : A →* kˣ := {
    toFun := c
    map_one' := Units.ext (smul_left_injective k nx (by dsimp only; rw [← law,map_one,Units.val_one,one_smul]; rfl))
    map_mul' := fun a b => Units.ext (smul_left_injective k nx (by
      dsimp only
      rw [← law,map_mul,LinearEquiv.mul_apply,law,law b,smul_smul,Units.val_mul])) }
  have sub : ν.ker ≤ χ.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply smul_left_injective k nx
    change (c g).val • x = (1 : kˣ).val • x
    rw [← law,MonoidHom.mem_ker.mp (ker hg),Units.val_one,one_smul]; rfl
  obtain ⟨δ,eq⟩ := Hecke.extend_on_image ν χ sub
  exact ⟨δ,fun g y => by rw [eq]; exact law g y⟩
end
end ACSP.ClassSet

namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    {U : OpenSubgroup L.H}
    {f : Classes J.points.diagonal.range U.toSubgroup → PadicAlgCl 2}
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
local notation "C₀" => regular L.H K₂
local notation "b₀" => pullClass (Δ) U.toSubgroup K₂ f
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable (D : ClassData J.points.diagonal.range) (e : PadicAlgCl 2 ≃+* ℂ)
    (Q : SimpleQuotient (regular L.H (PadicAlgCl 2))
      (pullClass J.points.diagonal.range U.toSubgroup (PadicAlgCl 2) f))
local notation "V₀" => (cyclic (C₀) (b₀) ⧸ Q.N)
local notation "liftQ" => componentMap D e U.isOpen Q

theorem finite_norm_component (hd : B.definite) (law : B.NormTheorem)
    (fin : FiniteDimensional K₂ (V₀)) (y : V₀) :
    liftQ y ∈ (Submodule.span K₂ (normForms (N) (Δ) U K₂)).map (pullClass (Δ) U.toSubgroup K₂) := by
  have : Nontrivial (V₀) := ⟨imageVector Q,0,Q.nz⟩
  let M := occurrence Q U.isOpen
  obtain ⟨χ,hχ⟩ := abelian_character (N).ν Q.σ Q.irreducible (J.finite_factors hd law M)
  let h := liftQ y
  have move (a b : L.H) : h (a*b) = (χ ((N).ν b)).val * h a := by
    change C₀ b (liftQ y) a = _
    rw [← component_action,hχ,map_smul,Pi.smul_apply]; rfl
  have fix (u : L.H) (hu : u ∈ U) : Q.σ u y = y := by
    have ht := (hχ u (imageVector Q)).symm.trans (image_fixed Q u hu)
    have eq := smul_left_injective K₂ (show imageVector Q ≠ 0 from Q.nz)
      (ht.trans (one_smul K₂ _).symm)
    rw [hχ,eq,one_smul]
  have left (g : L.H) (hg : g ∈ Δ) (a : L.H) : h (g*a) = h a :=
    M.left _ (M.liftForm D e y).property _ hg a
  let b : Classes (Δ) U.toSubgroup → K₂ := fun c => h c.out
  have val (a : L.H) : b (DoubleCoset.mk (Δ) U.toSubgroup a) = h a := by
    obtain ⟨g,hg,u,hu,eq⟩ := DoubleCoset.eq.mp (out_eq' (DoubleCoset.mk (Δ) U.toSubgroup a))
    change h _ = h a
    conv_rhs => rw [eq,mul_assoc,left g hg]
    exact (congrFun ((component_action D e U.isOpen Q u y).symm.trans
      (congrArg (componentMap D e U.isOpen Q) (fix u hu))) _).symm
  refine ⟨b,?_,funext val⟩
  have ev (a : L.H) : h a = (χ ((N).ν a)).val * h 1 := by simpa using move 1 a
  by_cases z : h 1 = 0
  · have bot : b = 0 := by
      funext c
      rw [← out_eq' c,val,ev,z,mul_zero]; rfl
    rw [bot]; exact Submodule.zero_mem _
  have norm : NormForm (U := U) (N) χ ((h 1)⁻¹ • b) := by
    intro a
    rw [Pi.smul_apply,smul_eq_mul,val,ev a,mul_comm _ (h 1),inv_mul_cancel_left₀ z]
  have mem := (Submodule.span K₂ (normForms (N) (Δ) U K₂)).smul_mem (h 1)
    (Submodule.subset_span (show (h 1)⁻¹ • b ∈ normForms (N) (Δ) U K₂ from ⟨χ,norm⟩))
  rwa [smul_inv_smul₀ z] at mem

end
end ACSP.LocalGroups
