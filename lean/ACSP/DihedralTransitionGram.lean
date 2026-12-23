import ACSP.DihedralChangeColumns
import ACSP.FiniteIsometries

/-! # Congruence between the diagonal form and the matrix of the two reflections -/
namespace ACSP.Hermitian.Orders
open MulOpposite Matrix Module Arithmetic LocalIsometry QuaternionModel
open scoped Matrix
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v₀" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable (q : ((Fin 3 ⊕ Fin m) → Dᵐᵒᵖ) ≃ₗ[Dᵐᵒᵖ] V)

open Form.UnitPair.Frame
variable {F : Type} [Field F] [NumberField F] [Algebra F D] (B : QuaternionModel F D)
    (d : (Fin 3 ⊕ Fin m) → Fˣ)
open NumberField IsDedekindDomain Topology FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 F))
local notation "ι" => algebraMap F (v.adicCompletion F)
local notation "loc" => B.toLocal (ι)
local notation "T" => factors B.opposite d
local notation "Gᵥ" => points B.opposite d v
local notation "Bᵥ" => B.opposite.localModel (ι)
local notation "dᵥ" => localDiagonal d (ι)
local notation "Dᵥ" => B.completed v

variable (iso : ∀ x y, H.h (q x) (q y) = (B.opposite.hermitian d).h x y)

omit [NumberField F] in
include iso in
theorem transition_gram :
    (transition A q).valᴴ * theta D m * (transition A q).val = weights D d := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [theta_mul,conjTranspose_apply,transition_entry]
  have e := A.gram (A.f.symm (q ((v₀) j))) (A.f.symm (q ((v₀) i)))
  rw [A.f.apply_symm_apply,A.f.apply_symm_apply,iso,gram_eq] at e
  have t := congrArg unop e.symm
  simp only [Finset.unop_sum,unop_mul,unop_star] at t
  rw [t]
  by_cases h : i = j
  · subst j
    simp only [gramMatrix,weights,Matrix.diagonal_apply_eq]
    rfl
  simp [gramMatrix,weights,h,Ne.symm h]

def transitionAt : (Matrix (J) (J) (Dᵥ))ˣ :=
  Units.map (loc).mapMatrix.toMonoidHom (transition A q)

include iso in
theorem transition_gram_at :
    (transitionAt A q B v).valᴴ * theta (Dᵥ) m * (transitionAt A q B v).val =
      weights (Dᵥ) (dᵥ) := by
  have t := congrArg (loc).mapMatrix (transition_gram A q B d iso)
  have eq : (loc).mapMatrix (theta D m) = theta (Dᵥ) m := by
    apply Matrix.ext
    intro i j
    simp [RingHom.mapMatrix_apply,theta,apply_ite (loc)]
  have adj (X : Matrix (J) (J) D) : (loc).mapMatrix Xᴴ = ((loc).mapMatrix X)ᴴ := by
    apply Matrix.ext
    intro i j
    exact B.local_star (ι) _
  have w : (loc).mapMatrix (weights D d) = weights (Dᵥ) (dᵥ) := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,weights,Matrix.diagonal_apply,
      apply_ite (loc),map_zero,B.local_scalar]
    rfl
  rw [map_mul,map_mul,eq,adj,w] at t
  exact t

end
end ACSP.Hermitian.Orders
