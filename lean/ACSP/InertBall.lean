import ACSP.TwoBallParameters
import ACSP.OrbitSpectrum

/-!
# The conclusions at a single good inert place

The matrix of the rational quaternion is integral with unit
determinant. Its determinant gives the local image of the reduced norm.
-/
namespace ACSP.Balls
open Sp.Line Matrix IsLocalRing Module
noncomputable section
section
variable {P k T : Type} [Field P] [Field k] [Group T] [TopologicalSpace P]
    [IsTopologicalRing P] [CharZero P] [LocallyCompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] {W Z U : Submodule k (T → k)}

structure Conjugation (D : Local k T P) (θ : T ≃* T) where
  B : (Matrix (Fin 2) (Fin 2) P)ˣ
  p : SL P → SL P
  comm : ∀ g, θ (D.i g) = D.i (p g)
  conj : ∀ g, (p g).val * B.val = B.val * g.val
  integral : ∀ i j, B.val i j ∈ D.d.O
  inv : B.val.det⁻¹ ∈ D.d.O

variable {D : Local k T P} {θ : T ≃* T} (E : Conjugation D θ)

theorem Conjugation.det : E.B.val.det ∈ D.d.O := by
  rw [det_fin_two]
  exact D.d.O.sub_mem (D.d.O.mul_mem (E.integral _ _) (E.integral _ _))
    (D.d.O.mul_mem (E.integral _ _) (E.integral _ _))

def Conjugation.multiplier (f : ℕ) : P := ((2^f : ℕ) : P)*E.B.val.det

theorem Conjugation.integral_multiplier (f : ℕ) : E.multiplier f ∈ D.d.O :=
  D.d.O.mul_mem (by simp only [Nat.cast_pow,Nat.cast_ofNat]; exact D.d.O.pow_mem (by simp) _) E.det

def Conjugation.Inert (f : ℕ) : Prop :=
  ¬IsSquare (-(residue D.d.O ⟨_,E.integral_multiplier f⟩))

def LocalPair (D : Local k T P) (a : P) (W Z : Submodule k (T → k)) : Prop :=
  (∃ c, Marked D c W ∧ Marked D (c*a) Z) ∧
  ∀ (d : Dual k W ≃ₗ[k] Z) (A : W →ₗ[k] T → k) (B : Z →ₗ[k] T → k),
    A ∈ away D.i W → B ∈ away D.i Z → EvenSpectrum D.i D.ψ D.d.O (product d A B)

end

variable {P k T : Type} [NontriviallyNormedField P] [Field k] [Group T] [CharZero P]
    [ProperSpace P] [TotallyDisconnectedSpace P] {W Z U : Submodule k (T → k)}
    {D : Local k T P} {θ : T ≃* T} (E : Conjugation D θ)

theorem Conjugation.pair [IsAlgClosed k] [CharP k 2] [FiniteDimensional k W]
    {f : ℕ} (inert : E.Inert f)
    (H : UnitBall D.i D.a D.axis D.d D.cl U) (le : W ≤ U)
    (tw : ∀ z ∈ Z, ∃ w ∈ W, z = fun t => w (θ t)^(2^f : ℕ)) :
    LocalPair D (E.multiplier f) W Z := by
  let α := iterateFrobeniusEquiv k 2 f
  have iq : (((2^f : ℕ) : P))⁻¹ ∈ D.d.O := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← inv_pow]
    exact D.d.O.pow_mem D.half _
  refine ⟨two_parameters D H le θ E.comm E.B E.conj E.integral E.det E.inv (2^f)
    (by simp) iq α (fun _ => rfl) tw,?_⟩
  intro d A B ha hb
  exact H.product_even θ E.comm E.B E.conj (2^f) α (fun _ => rfl)
    (E.integral_multiplier f) inert le tw d ha hb

end
end ACSP.Balls

