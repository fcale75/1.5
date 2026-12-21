import ACSP.ParityValuation

/-! # The same Hecke representatives survive adjoining all scalar ideles -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (hr : r ∈ E) (un : regularOff J d Y E)


theorem scalar_unit (c : Integral B v) (std : standardAt J d c)
    (z : 𝔸ᶠ[F]ˣ) (hv : FiniteIdeles.val v z = 1) :
    J.scalar v (component v z) ∈ L.K v := by
  let e : GL (Fin 2) Kᵥ ≃ₜ* L.G v := (secondGL c d J).chart
  have mem (b : 𝔸ᶠ[F]ˣ) (hb : FiniteIdeles.val v b = 1) :
      ∀ i j, (e.symm (J.scalar v (component v b))).val i j ∈ Oᵥ := by
    intro i j
    have int : (component v b).val ∈ Oᵥ := by
      change Valued.v (b.val v) ≤ 1
      rw [← coe_val,hb,WithZero.coe_one]
    have eq : (e.symm (J.scalar v (component v b))).val = (component v b).val •
        (1 : SplitUnitary.Two Kᵥ) := scalar_matrix J d c _
    rw [eq,Matrix.smul_apply,one_apply,smul_eq_mul]
    split <;> simp [int]
  have inv := mem z⁻¹ (by rw [map_inv,hv,inv_one])
  rw [map_inv,map_inv,map_inv] at inv
  have h : e (e.symm (J.scalar v (component v z))) ∈ L.K v :=
    (std _).mpr ⟨mem z hv,inv⟩
  rwa [ContinuousMulEquiv.apply_symm_apply] at h

theorem remove_scalar (q : away S E) (x y : L.H)
    (hx : x ∈ reps J d S Y hr un q) (hy : y ∈ reps J d S Y hr un q)
    (h : x⁻¹*y ∈ withScalars J.points.scalar Y.level.toSubgroup) : x⁻¹*y ∈ Y.level := by
  let w := q.val.val
  obtain ⟨z,b,hb,e⟩ := ((scalars J).mem _).mp h
  have hz : FiniteIdeles.val w z = 1 := by
    have eq := congrArg ((FiniteIdeles.val w).comp P.norms.ν) e
    simp only [MonoidHom.comp_apply,map_mul,map_inv,scalar_square,map_pow,
      integral_norm Y P w b hb,mul_one] at eq
    have ex : FiniteIdeles.val w (P.norms.ν x) = Multiplicative.ofAdd (-1:ℤ) :=
      congrArg Multiplicative.ofAdd (rep_value J d S Y hr un q hx)
    have ey : FiniteIdeles.val w (P.norms.ν y) = Multiplicative.ofAdd (-1:ℤ) :=
      congrArg Multiplicative.ofAdd (rep_value J d S Y hr un q hy)
    rw [ex,ey,inv_mul_cancel,sq] at eq
    have z0 : (FiniteIdeles.val w z).toAdd + (FiniteIdeles.val w z).toAdd = 0 :=
      congrArg Multiplicative.toAdd eq
    exact Multiplicative.toAdd.injective (show (FiniteIdeles.val w z).toAdd = 0 by omega)
  have sub : x⁻¹*y ∈ (L.factor w).incl.range :=
    (L.factor w).incl.range.mul_mem ((L.factor w).incl.range.inv_mem
      (rep_support J d S Y hr un q hx)) (rep_support J d S Y hr un q hy)
  obtain ⟨u,hu⟩ := sub
  have fld := full Y (un _ q.property).1
  have a : J.scalar w (component w z) * b w = u := by
    have eq := congrArg (L.factor w).proj (e.trans hu.symm)
    rw [(L.factor w).left] at eq
    exact eq
  rw [← hu,← a]
  exact fld.incl _ ((L.K w).mul_mem
    (scalar_unit J d (un _ q.property).2.1.2.some ((un _ q.property).2.2 _) z hz) (fld.proj _ hb))

theorem representatives (q : away S E) :
    Representatives (withScalars J.points.scalar Y.level.toSubgroup) (reps J d S Y hr un q) := by
  let Q := LocalGroups.Norms.operator Y.level_compact (primeAt J d S Y hr un q)
  constructor
  · intro x hx y hy h
    exact Q.representatives.distinct x hx y hy (remove_scalar J d S Y hr un q x y hx hy h)
  · intro w hw x hx
    obtain ⟨z,b,hb,rfl⟩ := ((scalars J).mem _).mp hw
    obtain ⟨y,hy,h⟩ := Q.representatives.cover b hb x hx
    refine ⟨y,hy,((scalars J).mem _).mpr ⟨z,_,h,?_⟩⟩
    have comm := Subgroup.mem_center_iff.mp (J.points.central ⟨z,rfl⟩) y⁻¹
    rw [← mul_assoc,← comm,mul_assoc,mul_assoc]

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

