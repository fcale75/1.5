import ACSP.CompletedQuaternion
import ACSP.PlaneRestrictionsAt

/-!
# Constructing the finite set of places used in the plane argument

Take the union of the primes defined by the t-adic embeddings, the
auxiliary prime and the division prime. Restrict the action of the
ambient group to those local factors.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

namespace AmbientPlane
variable {Y : AmbientPlane B d M}

structure LocalActions (Y : AmbientPlane B d M) where
  model : ∀ v : Pl, M.G v ≃* (B.planeAt d (algebraMap F (v.adicCompletion F))).group
  topology : ∀ v, IsInducing (fun g => ((model v g).val : (Fin 3 → B.completed v) → Fin 3 → B.completed v))
  diagonal : ∀ v g, model v (Y.loc v g) = B.localGroup d (algebraMap F (v.adicCompletion F)) g

namespace LocalActions
variable (Q : Y.LocalActions) (S : Set (HeightOneSpectrum (𝓞 F))) [Finite S] [Nonempty S]

def matrices : Y.Matrices where
  V := B.finitePlaces S
  index := fun s : S => s.val
  inj := Subtype.val_injective
  act s g := (Q.model s.val g).val
  ind s := Q.topology s.val
  ext s g := by
    change ((Q.model s.val (Y.loc s.val g)).val : (Fin 3 → B.completed s.val) → _) = _
    rw [Q.diagonal]
    rfl

def split {x : Place B ℚ_[t]} (hx : x.prime ∈ S) : (Q.matrices S).AtSplit x where
  s := (⟨x.prime,hx⟩ : S)
  eq := rfl
  f := x.matrixAt
  ct := x.matrixAt_continuous
  compat := x.matrixAt_rational

end LocalActions
end AmbientPlane

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    (C : PlaneCoordinates r Y P)
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) (x : Place B ℚ_[n])

def primes : Set (HeightOneSpectrum (𝓞 F)) :=
  insert C.w (insert x.prime (Set.range fun i => (v i).prime))

def joint (Q : Y.LocalActions) : C.Joint v x := by
  let S := C.primes v x
  have fin : S.Finite := ((Set.finite_range _).insert x.prime).insert C.w
  let _ : Finite S := fin.to_subtype
  let _ : Nonempty S := ⟨⟨C.w,Set.mem_insert _ _⟩⟩
  exact {
    Z := Q.matrices S
    div := ⟨(⟨C.w,Set.mem_insert _ _⟩ : S),rfl⟩
    split := fun i => Q.split S (Or.inr (Or.inr ⟨i,rfl⟩))
    aux := Q.split S (Or.inr (Set.mem_insert _ _)) }

end PlaneCoordinates
end
end ACSP.Arithmetic
