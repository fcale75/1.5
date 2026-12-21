import ACSP.ParityPeriods
import ACSP.PeriodDerivative
import ACSP.HorizontalPeriods
import ACSP.PeriodLattice

/-! # Semistable comparison over the original period rings

The Galois action and Frobenius are recorded in bases. The monodromy
equation is differential and the filtration is an equality of lattices.
Scalar invariants are supplied only over the base field. -/
namespace ACSP.TwoLines.Period
open Matrix OddDivision FiniteIdeles
open scoped Matrix
noncomputable section
local notation "L" => PadicAlgCl 2
variable {K I J : Type} [Field K] {π : Galois K →* GL (Fin 2) (PadicAlgCl 2)}
    {D : Filtered (PadicAlgCl 2) I J}

attribute [local instance] BasePeriods.ring BasePeriods.domain BasePeriods.charZero
  BasePeriods.alg BasePeriods.add BasePeriods.modW

structure Semistable (π : Galois K →* GL (Fin 2) L) (D : Filtered L I J) where
  C : I → Type
  [ring : ∀ i, CommRing (C i)]
  [alg : ∀ i, Algebra L (C i)]
  [nontrivial : ∀ i, Nontrivial (C i)]
  t : ∀ i, (C i)ˣ
  p : ∀ i, GL (Fin 2) (C i)
  frob : ∀ i, C i →ₐ[L] C (D.s i)
  shift : ∀ i, C i →ₐ[L] C i
  act : ∀ i, Galois K → C i →ₐ[L] C i
  plus : ∀ j, Subalgebra L (C (D.base j))
  frob_t : ∀ i, frob i (t i).val = (t (D.s i)).val * algebraMap L (C (D.s i)) 2
  frob_p : ∀ i, (p (D.s i)).val =
    extend (C (D.s i)) (D.φ i).val * send (frob i) (p i).val
  act_t : ∀ i g, act i g ((t i)⁻¹).val =
    ((t i)⁻¹).val * algebraMap L (C i) ((cyclo₂ K g)⁻¹).val
  act_p : ∀ i g, ((p i)⁻¹).val = extend (C i) (π g).val * send (act i g) ((p i)⁻¹).val
  periods : BasePeriods ℚ_[2] (Galois K)
  components : Components periods D.s D.base C frob shift act plus
  d : ∀ i, C i →ₗ[L] C i
  compatible : ∀ t i, components.split (periods.diff.rTensor L t) i =
    d i (components.split t i)
  crystalline_t : ∀ i, d i (t i).val = 0
  horizontal : ∀ i a b, d i ((p i).val a b) = -(extend (C i) (D.N i) * (p i).val) a b
  regular : ∀ j, (t (D.base j)).val ∈ plus j
  filtered : ∀ j Z, filtrationZero (plus j) (t (D.base j)) (D.Fil j 1) Z ↔
    integral (plus j) ((p (D.base j)).inv * Z)

attribute [local instance] Semistable.ring Semistable.alg Semistable.nontrivial

def Semistable.matrices [Finite I] (P : Semistable π D) : Matrices π D where
  C := P.C
  t := P.t
  p := P.p
  frob := P.frob
  shift := P.shift
  act := P.act
  plus := P.plus
  frob_t := P.frob_t
  frob_p := P.frob_p
  shift_t i := by
    have e : P.d i (P.d i (P.t i).val) = 0 := by rw [P.crystalline_t,map_zero]
    rw [P.components.translate P.d P.compatible i _ e,P.crystalline_t,add_zero]
  shift_p i := horizontal_translation (P.d i) (D.N i) (P.p i).val (P.shift i)
    (P.components.translate P.d P.compatible i) (square_zero D.s D.φ D.N D.relation i)
    (P.horizontal i)
  act_t := P.act_t
  act_p := P.act_p
  filtration j := filtrationZero.adapted (P.regular j) (P.filtered j)
  fixed := P.components.fixed
  fundamental := P.components.fundamental

def steinberg (π : Galois K →* GL (Fin 2) L) : Prop :=
  ∃ (I J : Type) (_ : Finite I) (D : Filtered L I J),
    D.N ≠ 0 ∧ Nonempty (Semistable π D)

theorem steinberg.periods (h : steinberg π) : withMonodromy π := by
  obtain ⟨I,J,fin,D,nz,⟨P⟩⟩ := h
  exact ⟨I,J,fin,D,nz,⟨P.matrices⟩⟩

theorem steinberg.tate_map (h : steinberg π) :
    ∃ A : Two L, TateMap π 1 A ∧ A ≠ 0 ∧ A*A = 0 :=
  h.periods.tate_map

end
end ACSP.TwoLines.Period
