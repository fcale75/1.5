import ACSP.DihedralTransitionGram

/-! # A closed embedding in the coordinates of the reflection frame at every finite place -/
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

def frameAt : Gᵥ →* Matrix (J) (J) (Dᵥ) :=
  moved (Bᵥ) (dᵥ) (transitionAt A q B v)

theorem frameAt_closed : IsClosedEmbedding (frameAt A q B d v) :=
  moved_closed (Bᵥ) (dᵥ) (transitionAt A q B v)

theorem frameAt_image (iso : ∀ x y, H.h (q x) (q y) = (B.opposite.hermitian d).h x y)
    (N : Matrix (J) (J) (Dᵥ)) :
    N ∈ Set.range (frameAt A q B d v) ↔ Nᴴ * theta (Dᵥ) m * N = theta (Dᵥ) m :=
  moved_gram (Bᵥ) (dᵥ) (transitionAt A q B v) _ (transition_gram_at A q B d v iso) N

theorem opposite_local (x : Dᵐᵒᵖ) :
    star (B.opposite.toLocal (ι) x) = (loc) (unop x) := by
  change star ((loc) (star (unop x))) = _
  rw [B.local_star,star_star]

theorem columns_rational (g : (B.opposite.hermitian d).group) :
    columns (Bᵥ) (dᵥ) ((T).loc v g) =
      (loc).mapMatrix (coeff g.val.toLinearMap) := by
  apply Matrix.ext
  intro i j
  change star (((T).model v ((T).loc v g)).val
    (Pi.basisFun (B.opposite.completed v) _ j) i) = _
  rw [(T).loc_apply,← basis_map (B.opposite.toLocal (ι)) j,localGroup,extendGroup_point,
    Function.comp_apply,opposite_local]
  rfl

theorem frameAt_rational (g : H.group) (h : (B.opposite.hermitian d).group)
    (act : ∀ x, g.val (q x) = q (h.val x)) :
    frameAt A q B d v ((T).loc v h) = (loc).mapMatrix (A.matrixRep g) := by
  erw [frameAt,moved_apply,columns_rational,
    ← transition_action A q g h.val act,map_mul,map_mul]
  rfl

end
end ACSP.Hermitian.Orders
