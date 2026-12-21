import ACSP.UnitaryAtSplit
import ACSP.WittMatrix
import ACSP.NormForms
import ACSP.FrameSignature

/-!
# Hyperbolic pairs for every frame over the rationals

The norm form of (a,-d₂/d₁) represents -d₀/d₁. This is precisely
the assertion that the diagonal ternary form over F(√a) has an
isotropic vector with first coordinate one.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Matrix QuasiSplit Depth Hermitian.Form
open scoped Matrix
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} (z : B.PlaneFrame d)
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))} {p : ℕ} [Fact p.Prime]
local notation "E" => QuadraticAlgebra F B.a 0
local notation "H" => B.hermitian d
local notation "ι" => B.quad.toRingHom
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

namespace WittFrame
variable [Subsingleton (F →+* ℝ)] {σ : F →+* ℝ} {a : F}

set_option maxHeartbeats 900000 in
theorem of_signature (n : NormForms B.a)
    (sig : Signature (B.hermitian d) σ (basis D 0) a) : Nonempty (WittFrame z) := by
  obtain ⟨q,gram,_,neg,pos,_⟩ := sig.frame z
  let e := algebraMap F E
  let l (i : Fin 3) := e (q i).val
  have nz (i : Fin 3) : l i ≠ 0 := (map_ne_zero e).mpr (q i).ne_zero
  have fixed (i : Fin 3) : star (l i) = l i := fixed_scalar B _
  obtain ⟨x,y,iso⟩ := n.ternary neg (pos 1 (by decide)) (pos 2 (by decide))
  obtain ⟨A,hA⟩ := pair_change (nz 0) iso (fixed 0) (fixed 1) (fixed 2)
  refine ⟨Matrix.diagonal ![l 0,l 1,l 2],?_,A,-l 0*l 1*l 2,
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (nz 0)) (nz 1)) (nz 2),?_,hA⟩
  · intro i j
    rw [gram,show ![l 0,l 1,l 2] = l from by funext i; fin_cases i <;> rfl]
    by_cases h : i = j
    · subst j
      simp only [gramMatrix,diagonal_apply_eq]
      exact (B.quad.commutes _).symm
    simp [gramMatrix,h]
  rw [star_mul,star_mul,star_neg,fixed,fixed,fixed]
  ring

theorem from_norms (n : NormForms B.a) (sig : Signature (B.hermitian d) σ (basis D 0) a)
    (T : IsometryFactors B d M) (std : T.standard) (x : Place B ℚ_[p]) :
    (x.subgroup z).map ((T.actions std).chart x).place.factor.incl ≤
      adelic (T.diagonal std) (specialGroup z) := by
  obtain ⟨W⟩ := of_signature z n sig
  exact W.special T std x

end WittFrame
end
end ACSP.Arithmetic
