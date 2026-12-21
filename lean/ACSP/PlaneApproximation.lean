import ACSP.CompletedFrame
import ACSP.StrongApproximation
import ACSP.PlaneChart

/-!
# Local equations for the two strong approximation theorems on the plane

The stabilizer fixes the last vector. For a varying orthogonal frame use
the special unitary group over the quadratic algebra at every finite
place, whether it is a field or a product.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Module Sp NumberField IsDedekindDomain
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {t : ℕ} [Fact t.Prime]
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M}

namespace AmbientPlane.LocalActions
variable (Q : Y.LocalActions) (z : B.PlaneFrame d) (v : HeightOneSpectrum (𝓞 F))
local notation "ι" => algebraMap F (v.adicCompletion F)
local notation "C" => B.localModel ι

def lastStabilizer : Subgroup (M.G v) :=
  (MulAction.stabilizer
    ((Fin 3 → B.completed v) ≃ₗ[B.completed v] (Fin 3 → B.completed v))
    (Pi.basisFun (B.completed v) (Fin 3) 2)).comap
      ((B.planeAt d ι).group.subtype.comp (Q.model v).toMonoidHom)

def specialUnitary : Subgroup (M.G v) :=
  ((B.planeAt d ι).special (C).quad.toRingHom
    (fun i => B.toLocal ι ∘ z.vectors i)).comap (Q.model v).toMonoidHom

theorem last_rational {g : (B.hermitian d).group} (hg : g ∈ B.stabilizer d) :
    Y.diagonal g v ∈ Q.lastStabilizer v := by
  change (Q.model v (Y.loc v g)).val (Pi.basisFun (B.completed v) (Fin 3) 2) =
    Pi.basisFun (B.completed v) (Fin 3) 2
  rw [Q.diagonal,← basis_map (B.toLocal ι) 2,localGroup,extendGroup_point,
    (B.stabilizer_iff d g).mp hg]

theorem special_rational {g : (B.hermitian d).group} (hg : g ∈ specialGroup z) :
    Y.diagonal g v ∈ Q.specialUnitary z v := by
  let f : QuadraticAlgebra F B.a 0 →+* QuadraticAlgebra (v.adicCompletion F) (ι B.a) 0 :=
    { toFun := fun a => ⟨ι a.re,ι a.im⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
      map_add' := by intros; ext <;> simp
      map_mul' := by intros; ext <;> simp }
  have square (a : QuadraticAlgebra F B.a 0) :
      B.toLocal ι (B.quad.toRingHom a) = (C).quad.toRingHom (f a) := by
    change B.mapCoefficients ι (B.equiv (B.quad a)) = (C).quad (f a)
    have h : (C).quad (f a) = ⟨(f a).re,(f a).im,0,0⟩ := (C).quad_apply _
    rw [h,B.quad_apply]
    ext <;> simp [mapCoefficients,f]
  change Q.model v (Y.loc v g) ∈ (B.planeAt d ι).special (C).quad.toRingHom
    (fun i => B.toLocal ι ∘ z.vectors i)
  rw [Q.diagonal]
  exact extend_special _ _ _ _ square (B.local_form d ι) z.vectors hg

structure Strong (Q : Y.LocalActions) : Prop where
  stabilizer : StrongApproximation Y.diagonal (B.stabilizer d) Q.lastStabilizer
  unitary : ∀ z, StrongApproximation Y.diagonal (specialGroup z) (Q.specialUnitary z)

/-- The split factors needed by the comparison on the unitary surfaces.
The other places impose no approximation condition on the special groups. -/
structure SplitStrong (Q : Y.LocalActions) : Prop where
  stabilizer : StrongApproximation Y.diagonal (B.stabilizer d) Q.lastStabilizer
  special : ∀ (z : B.PlaneFrame d) {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p]),
    (x.subgroup z).map (Q.chart x).place.factor.incl ≤ adelic Y.diagonal (specialGroup z)

variable {Q} (h : Q.Strong) (x : Place B ℚ_[t])

theorem SplitStrong.coordinate (hs : Q.SplitStrong) :
    (x.coordinate d).map (Q.chart x).place.factor.incl ≤ adelic Y.diagonal (B.stabilizer d) := by
  rintro _ ⟨g,hg,rfl⟩
  apply hs.stabilizer.factor x.prime (g := Q.symplectic x g)
  change (Q.model x.prime (Q.symplectic x g)).val (Pi.basisFun (B.completed x.prime) (Fin 3) 2) =
    Pi.basisFun (B.completed x.prime) (Fin 3) 2
  rw [Q.symplectic_apply]
  exact x.completed_coordinate d g hg

include h in
theorem Strong.special :
    (x.subgroup z).map (Q.chart x).place.factor.incl ≤ adelic Y.diagonal (specialGroup z) := by
  rintro _ ⟨g,hg,rfl⟩
  apply (h.unitary z).factor x.prime (g := Q.symplectic x g)
  rw [specialUnitary,Subgroup.mem_comap,MulEquiv.coe_toMonoidHom,Q.symplectic_apply]
  exact x.completed_special g z hg

include h in
theorem Strong.at_split : Q.SplitStrong :=
  ⟨h.stabilizer,fun z _ _ x => h.special z x⟩

include h in
theorem Strong.coordinate :
    (x.coordinate d).map (Q.chart x).place.factor.incl ≤ adelic Y.diagonal (B.stabilizer d) :=
  h.at_split.coordinate x

end AmbientPlane.LocalActions
end
end ACSP.Arithmetic

